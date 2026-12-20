module gamma.parsgen.ell1.Analysis;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Symbol : Symbol;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.Terminal : Terminal;
import gamma.util.Position : markError;
import std.algorithm : canFind;

/** Predictive decisions keyed by the original grammar objects. */
public class Analysis
{
    private Grammar grammar;
    private GrammarProperties properties;
    private int[][Symbol] firstBySymbol;
    private int[][Nonterminal] followByNonterminal;
    private int[][Alternative] directorByAlternative;
    private int[][Node] followByOccurrence;
    private bool valid_ = true;

    public this(Grammar grammar)
    in (grammar.isPlain)
    {
        this.grammar = grammar;
        this.properties = new GrammarProperties(grammar, grammar.starredNonterminals);
        foreach (terminal; grammar.terminals)
            this.firstBySymbol[terminal] = [cast(int) terminal.index + 3];
        foreach (nonterminal; grammar.nonterminals)
        {
            this.firstBySymbol[nonterminal] = null;
            this.followByNonterminal[nonterminal] = null;
        }
        computeFirst;
        computeFollow;
        computeOccurrenceFollow;
        checkLeftRecursion;
        computeDirectors;
    }

    public bool valid() const
    {
        return this.valid_;
    }

    public bool isPredicate(Symbol symbol)
    {
        return symbol != this.grammar.startSymbol && this.properties.isStrongNullable(symbol);
    }

    public int[] first(Symbol symbol)
    {
        return this.firstBySymbol.get(symbol, null).dup;
    }

    public int[] first(Node node)
    {
        auto occurrence = cast(SymbolNode) node;
        assert(occurrence !is null);
        return first(occurrence.symbol);
    }

    public int[] first(Alternative alternative)
    {
        return firstOf(alternative.rhs);
    }

    public int[] follow(Nonterminal nonterminal)
    {
        return this.followByNonterminal.get(nonterminal, null).dup;
    }

    public int[] follow(Node occurrence)
    {
        return this.followByOccurrence.get(occurrence, null).dup;
    }

    public int[] director(Alternative alternative)
    {
        return this.directorByAlternative.get(alternative, null).dup;
    }

    private bool nullable(Node[] nodes)
    {
        foreach (node; nodes)
        {
            auto occurrence = cast(SymbolNode) node;
            assert(occurrence !is null);
            if (!this.properties.isNullable(occurrence.symbol))
                return false;
        }
        return true;
    }

    private int[] firstOf(Node[] nodes)
    {
        int[] tokens = null;
        foreach (node; nodes)
        {
            auto occurrence = cast(SymbolNode) node;
            assert(occurrence !is null);
            cast(void) merge(tokens, first(occurrence.symbol));
            if (!this.properties.isNullable(occurrence.symbol))
                break;
        }
        return tokens;
    }

    private void computeFirst()
    {
        bool changed = true;
        while (changed)
        {
            changed = false;
            foreach (rule; this.grammar.rules)
                foreach (alternative; rule.alternatives)
                    changed |= merge(this.firstBySymbol[rule.lhs.nonterminal], first(alternative));
        }
    }

    private void computeFollow()
    {
        this.followByNonterminal[this.grammar.startSymbol] = [0];
        bool changed = true;
        while (changed)
        {
            changed = false;
            foreach (rule; this.grammar.rules)
                foreach (alternative; rule.alternatives)
                    changed |= propagateFollow(alternative);
        }
    }

    private void computeOccurrenceFollow()
    {
        foreach (rule; this.grammar.rules)
            foreach (alternative; rule.alternatives)
                foreach (nodeIndex, occurrence; alternative.rhs)
                    this.followByOccurrence[occurrence] = followAfter(alternative, nodeIndex);
    }

    private bool propagateFollow(Alternative alternative)
    {
        bool changed = false;
        foreach (index, node; alternative.rhs)
        {
            auto occurrence = cast(SymbolNode) node;
            assert(occurrence !is null);
            auto nonterminal = cast(Nonterminal) occurrence.symbol;
            if (nonterminal is null || isPredicate(nonterminal))
                continue;
            changed |= merge(this.followByNonterminal[nonterminal], followAfter(alternative, index));
        }
        return changed;
    }

    private int[] followAfter(Alternative alternative, size_t nodeIndex)
    {
        auto suffix = alternative.rhs[nodeIndex + 1 .. $];
        auto tokens = firstOf(suffix);
        if (nullable(suffix))
            cast(void) merge(tokens, follow(alternative.lhs.nonterminal));
        return tokens;
    }

    private void checkLeftRecursion()
    {
        Nonterminal[][Nonterminal] leftCorners;
        foreach (rule; this.grammar.rules)
            foreach (alternative; rule.alternatives)
                leftCorners[rule.lhs.nonterminal] ~= leftCornersOf(alternative);
        foreach (rule; this.grammar.rules)
        {
            auto nonterminal = rule.lhs.nonterminal;
            Nonterminal[] pending = leftCorners.get(nonterminal, null).dup;
            Nonterminal[] visited = null;
            for (size_t index = 0; index < pending.length; ++index)
            {
                auto candidate = pending[index];
                if (candidate == nonterminal)
                {
                    rule.lhs.position.markError("left recursion");
                    this.valid_ = false;
                    break;
                }
                if (!visited.canFind(candidate))
                {
                    visited ~= candidate;
                    pending ~= leftCorners.get(candidate, null);
                }
            }
        }
    }

    private Nonterminal[] leftCornersOf(Alternative alternative)
    {
        Nonterminal[] result = null;
        foreach (node; alternative.rhs)
        {
            auto occurrence = cast(SymbolNode) node;
            assert(occurrence !is null);
            auto nonterminal = cast(Nonterminal) occurrence.symbol;
            if (nonterminal !is null && !isPredicate(nonterminal))
                result ~= nonterminal;
            if (!this.properties.isNullable(occurrence.symbol))
                break;
        }
        return result;
    }

    /** Earlier alternatives own their lookaheads. A later alternative with
     * fewer lookaheads warns; an entirely shadowed alternative is an error. */
    private void computeDirectors()
    {
        foreach (rule; this.grammar.rules)
        {
            if (isPredicate(rule.lhs.nonterminal))
                continue;
            int[] used = null;
            foreach (alternative; rule.alternatives)
                assignDirector(alternative, used);
        }
    }

    private void assignDirector(Alternative alternative, ref int[] used)
    {
        import log : warn;

        auto tokens = first(alternative);
        if (nullable(alternative.rhs))
            cast(void) merge(tokens, follow(alternative.lhs.nonterminal));
        int[] remaining = null;
        foreach (token; tokens)
            if (!used.canFind(token))
                remaining ~= token;
        if (remaining.length != tokens.length)
        {
            if (remaining.length == 0)
            {
                alternative.position.markError("alternative completely shadowed");
                this.valid_ = false;
            }
            else
                warn!"alternative partially shadowed\n%s"(alternative.position);
        }
        this.directorByAlternative[alternative] = remaining;
        cast(void) merge(used, tokens);
    }
}

private bool merge(ref int[] target, const int[] source)
{
    const oldLength = target.length;
    foreach (token; source)
        if (!target.canFind(token))
            target ~= token;
    return target.length != oldLength;
}
