module gamma.parsgen.ell1.Analysis;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.hyper.EBNFConverter : convert;
import gamma.grammar.hyper.Operator : directNamedOperator, Operator;
import gamma.grammar.hyper.Option : Option;
import gamma.grammar.hyper.Repetition : Repetition;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.grammar.Symbol : Symbol;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.Terminal : Terminal;
import gamma.parsgen.ell1.LexicalAnalysis : LexicalAnalysis;
import gamma.util.Position : markError, Position;
import std.algorithm : canFind;
import std.typecons : Flag, No, Yes;

/** Predictive decisions keyed by the original grammar objects. */
public final class Analysis
{
    private Grammar grammar;
    private GrammarProperties properties;
    private int[][Symbol] firstBySymbol;
    private int[][Nonterminal] followByNonterminal;
    private int[][Alternative] directorByAlternative;
    private int[][Node] followByOccurrence;
    private Rule[Nonterminal] bodyByNonterminal;
    private Operator[Nonterminal] operatorByNonterminal;
    private Nonterminal[Operator] nonterminalByOperator;
    private int[][Operator] exitByOperator;
    private bool valid_ = true;
    private LexicalAnalysis lexical;

    public this(Grammar grammar, Grammar plainGrammar = null,
        Flag!"ignoreRegularMarks" ignoreRegularMarks = No.ignoreRegularMarks)
    {
        this.grammar = grammar;
        if (plainGrammar is null)
            plainGrammar = grammar.isPlain ? grammar : grammar.convert;
        this.properties = new GrammarProperties(plainGrammar, grammar.starredNonterminals);
        foreach (terminal; grammar.terminals)
            this.firstBySymbol[terminal] = [cast(int) terminal.index + 3];
        foreach (nonterminal; grammar.nonterminals)
        {
            this.firstBySymbol[nonterminal] = null;
            this.followByNonterminal[nonterminal] = null;
        }
        foreach (rule; grammar.rules)
            collect(rule, rule.lhs.nonterminal);
        this.lexical = new LexicalAnalysis(grammar, this.properties, this.bodyByNonterminal,
            &symbolOf, &isPredicate, ignoreRegularMarks);
        this.valid_ = this.lexical.valid;
        computeFirst;
        computeFollow;
        computeOccurrenceFollow;
        checkLeftRecursion;
        computeDirectors;
        foreach (rule; grammar.rules)
            if (auto operator = rule.directNamedOperator)
            {
                auto tokens = entryDirector(operator);
                cast(void) merge(tokens, exitDirector(operator));
                this.directorByAlternative[rule.alternatives[0]] = tokens;
            }
    }

    public bool valid() const
    {
        return this.valid_;
    }

    public bool isNullable(Symbol symbol)
    {
        return this.properties.isNullable(symbol);
    }

    public bool isPredicate(Symbol symbol)
    {
        return symbol != this.grammar.startSymbol && this.properties.isStrongNullable(symbol);
    }

    /** Returns whether the nonterminal is parsed in lexical scanner mode. */
    public bool isLexical(Nonterminal nonterminal) const
    {
        return this.lexical.isLexical(nonterminal);
    }

    /** Returns whether an option or repetition may prefer continuation at a lexical tail. */
    public bool isLexicalTail(Nonterminal nonterminal) const
    {
        return this.lexical.isLexicalTail(nonterminal);
    }

    public bool crossesLexicalBoundary(Nonterminal lhs, Symbol rhs) const
    {
        return this.lexical.crossesLexicalBoundary(lhs, rhs);
    }

    public int[] first(Symbol symbol)
    {
        return this.firstBySymbol.get(symbol, null).dup;
    }

    public int[] first(Node node)
    {
        return first(symbolOf(node));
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

    /** Returns the effective nonterminal of an original operator occurrence. */
    public Symbol symbolOf(Node node)
    {
        if (auto operator = cast(Operator) node)
            return this.nonterminalByOperator[operator];

        auto occurrence = cast(SymbolNode) node;

        assert(occurrence !is null);
        return occurrence.symbol;
    }

    /** Returns the original body emitted for the given effective nonterminal. */
    public Rule body(Nonterminal nonterminal)
    {
        return this.bodyByNonterminal.get(nonterminal, null);
    }

    public Operator operatorOf(Nonterminal nonterminal)
    {
        return this.operatorByNonterminal.get(nonterminal, null);
    }

    public int[] exitDirector(Operator operator)
    {
        return this.exitByOperator.get(operator, null).dup;
    }

    public int[] entryDirector(Operator operator)
    {
        int[] tokens = null;
        foreach (alternative; operator.rule.alternatives)
            cast(void) merge(tokens, director(alternative));
        return tokens;
    }

    private void collect(Rule rule, Nonterminal nonterminal)
    {
        if (auto operator = rule.directNamedOperator)
        {
            collectOperator(operator, nonterminal);
            return;
        }
        this.bodyByNonterminal[nonterminal] = rule;
        foreach (alternative; rule.alternatives)
            foreach (node; alternative.rhs)
                if (auto operator = cast(Operator) node)
                    collectOperator(operator, operator.rule.lhs.nonterminal);
    }

    private void collectOperator(Operator operator, Nonterminal nonterminal)
    {
        this.operatorByNonterminal[nonterminal] = operator;
        this.nonterminalByOperator[operator] = nonterminal;
        collect(operator.rule, nonterminal);
    }

    private bool nullable(Node[] nodes)
    {
        foreach (node; nodes)
        {
            if (!this.properties.isNullable(symbolOf(node)))
                return false;
        }
        return true;
    }

    private int[] firstOf(Node[] nodes)
    {
        int[] tokens = null;
        foreach (node; nodes)
        {
            cast(void) merge(tokens, first(node));
            if (!this.properties.isNullable(symbolOf(node)))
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
            foreach (nonterminal, rule; this.bodyByNonterminal)
                foreach (alternative; rule.alternatives)
                    changed |= merge(this.firstBySymbol[nonterminal], first(alternative));
        }
    }

    private void computeFollow()
    {
        this.followByNonterminal[this.grammar.startSymbol] = [0];
        bool changed = true;
        while (changed)
        {
            changed = false;
            foreach (nonterminal, rule; this.bodyByNonterminal)
                foreach (alternative; rule.alternatives)
                    changed |= propagateFollow(nonterminal, alternative);
        }
    }

    private void computeOccurrenceFollow()
    {
        foreach (nonterminal, rule; this.bodyByNonterminal)
            foreach (alternative; rule.alternatives)
                foreach (nodeIndex, occurrence; alternative.rhs)
                    this.followByOccurrence[occurrence] = followAfter(nonterminal, alternative, nodeIndex);
        foreach (operator, nonterminal; this.nonterminalByOperator)
            if (operator !in this.followByOccurrence)
                this.followByOccurrence[operator] = follow(nonterminal);
    }

    private bool propagateFollow(Nonterminal lhs, Alternative alternative)
    {
        bool changed = false;
        foreach (index, node; alternative.rhs)
        {
            auto nonterminal = cast(Nonterminal) symbolOf(node);
            if (nonterminal is null || isPredicate(nonterminal))
                continue;
            changed |= merge(this.followByNonterminal[nonterminal], followAfter(lhs, alternative, index));
        }
        return changed;
    }

    private int[] followAfter(Nonterminal lhs, Alternative alternative, size_t nodeIndex)
    {
        auto suffix = alternative.rhs[nodeIndex + 1 .. $];
        auto tokens = firstOf(suffix);
        if (crossesLexicalBoundary(lhs, symbolOf(alternative.rhs[nodeIndex])))
            cast(void) merge(tokens, [2]);
        if (nullable(suffix))
        {
            cast(void) merge(tokens, follow(lhs));
            if (cast(Repetition) operatorOf(lhs))
                cast(void) merge(tokens, first(lhs));
        }
        return tokens;
    }

    private void checkLeftRecursion()
    {
        Nonterminal[][Nonterminal] leftCorners;
        foreach (nonterminal, rule; this.bodyByNonterminal)
            foreach (alternative; rule.alternatives)
                leftCorners[nonterminal] ~= leftCornersOf(alternative);
        foreach (nonterminal, rule; this.bodyByNonterminal)
        {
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
            auto nonterminal = cast(Nonterminal) symbolOf(node);
            if (nonterminal !is null && !isPredicate(nonterminal))
                result ~= nonterminal;
            if (!this.properties.isNullable(symbolOf(node)))
                break;
        }
        return result;
    }

    /** Earlier alternatives own their lookaheads. A later alternative with
     * fewer lookaheads warns; an entirely shadowed alternative is an error. */
    private void computeDirectors()
    {
        foreach (nonterminal, rule; this.bodyByNonterminal)
        {
            if (isPredicate(nonterminal))
                continue;
            int[] used = null;
            foreach (alternative; rule.alternatives)
                assignDirector(nonterminal, alternative, used);
            auto operator = operatorOf(nonterminal);
            if (cast(Option) operator || cast(Repetition) operator)
                this.exitByOperator[operator] = assignTokens(follow(nonterminal), used, operator.position,
                    isLexicalTail(nonterminal) && !used.canFind(2) ? Yes.suppressConflict : No.suppressConflict);
        }
    }

    private void assignDirector(Nonterminal nonterminal, Alternative alternative, ref int[] used)
    {
        auto tokens = first(alternative);
        if (nullable(alternative.rhs))
        {
            cast(void) merge(tokens, follow(nonterminal));
            if (cast(Repetition) operatorOf(nonterminal))
            {
                alternative.position.markError("nullable repetition body");
                this.valid_ = false;
                cast(void) merge(tokens, first(nonterminal));
            }
        }
        this.directorByAlternative[alternative] = assignTokens(tokens, used, alternative.position);
    }

    private int[] assignTokens(int[] tokens, ref int[] used, Position position,
        Flag!"suppressConflict" suppressConflict = No.suppressConflict)
    {
        import log : warn;

        int[] remaining = null;
        foreach (token; tokens)
            if (!used.canFind(token))
                remaining ~= token;
        if (!suppressConflict && remaining.length != tokens.length)
        {
            if (remaining.length == 0)
            {
                position.markError("alternative completely shadowed");
                this.valid_ = false;
            }
            else
                warn!"alternative partially shadowed\n%s"(position);
        }
        cast(void) merge(used, tokens);
        return remaining;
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
