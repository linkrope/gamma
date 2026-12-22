module gamma.parsgen.ell1.Analysis;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.grammar.Symbol : Symbol;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : endToken, firstUserToken, separatorToken;
import gamma.parsgen.ell1.LexicalAnalysis : LexicalAnalysis;
import gamma.parsgen.ell1.OperatorWarnings : warnOperators;
import gamma.parsgen.ell1.TokenSet : merge;
import gamma.util.Position : markError, Position;
import std.algorithm : canFind, filter;
import std.array : array;
import std.range : empty;
import std.typecons : Flag, No, Yes;

/** Computes the predictive decisions required to generate an ELL(1) parser. */
public Analysis generateParser(LoweredGrammar grammar, Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
{
    import std.exception : enforce;

    auto analysis = new Analysis(grammar, parsesLexicalNonterminals);

    enforce(analysis.valid, "invalid ELL(1) grammar");
    return analysis;
}

/** Predictive decisions for the plain grammar. */
public final class Analysis
{
    private LoweredGrammar grammar;
    private GrammarProperties properties;
    private int[][Symbol] firstBySymbol;
    private int[][Nonterminal] followByNonterminal;
    private int[][Alternative] directorByAlternative;
    private int[][Node] followByOccurrence;
    private bool valid_ = true;
    private LexicalAnalysis lexical;

    public this(LoweredGrammar grammar,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals)
    in (grammar.grammar !is null && grammar.isPlain)
    {
        this.grammar = grammar;
        this.properties = new GrammarProperties(this.grammar, this.grammar.starredNonterminals);
        foreach (terminal; this.grammar.terminals)
            this.firstBySymbol[terminal] = [cast(int) terminal.index + firstUserToken];
        foreach (nonterminal; this.grammar.nonterminals)
        {
            this.firstBySymbol[nonterminal] = null;
            this.followByNonterminal[nonterminal] = null;
        }
        this.lexical = new LexicalAnalysis(this.grammar, this.properties, &symbolOf, &isPredicate,
            parsesLexicalNonterminals);
        this.valid_ = this.lexical.valid;
        computeFirst;
        computeFollow;
        computeOccurrenceFollow;
        checkLeftRecursion;
        computeDirectors;
        if (this.valid_)
            warnOperators(this.grammar, this);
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

    /** Returns whether a nonterminal requires a generated parser procedure. */
    public bool isGenerated(Nonterminal nonterminal)
    {
        return this.grammar.ruleOf(nonterminal) !is null && !isPredicate(nonterminal)
            && this.properties.isProductive(nonterminal) && this.properties.isReachable(nonterminal);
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

    public int[] first(Symbol symbol) const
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

    public int[] follow(Nonterminal nonterminal) const
    {
        return this.followByNonterminal.get(nonterminal, null).dup;
    }

    public int[] follow(Node occurrence) const
    {
        return this.followByOccurrence.get(occurrence, null).dup;
    }

    public int[] director(const Alternative alternative) const
    {
        return this.directorByAlternative.get(alternative, null).dup;
    }

    /** Returns the symbol of a plain grammar occurrence. */
    public Symbol symbolOf(Node node)
    {
        auto occurrence = cast(SymbolNode) node;

        assert(occurrence !is null);
        return occurrence.symbol;
    }

    public int[] exitDirector(const Nonterminal nonterminal) const
    {
        auto alternative = this.grammar.exitAlternative(nonterminal);

        return alternative !is null ? director(alternative) : null;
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
        auto rules = this.grammar.rules;
        bool changed = true;

        while (changed)
        {
            changed = false;
            foreach (rule; rules)
                foreach (alternative; rule.alternatives)
                    changed |= merge(this.firstBySymbol[rule.lhs.nonterminal], first(alternative));
        }
    }

    private void computeFollow()
    {
        this.followByNonterminal[this.grammar.startSymbol] = [endToken];

        auto rules = this.grammar.rules;
        bool changed = true;

        while (changed)
        {
            changed = false;
            foreach (rule; rules)
                foreach (alternative; rule.alternatives)
                    changed |= propagateFollow(rule.lhs.nonterminal, alternative);
        }
    }

    private void computeOccurrenceFollow()
    {
        foreach (rule; this.grammar.rules)
            foreach (alternative; rule.alternatives)
                foreach (nodeIndex, occurrence; alternative.rhs)
                    this.followByOccurrence[occurrence] = followAfter(rule.lhs.nonterminal, alternative, nodeIndex);
    }

    private bool propagateFollow(Nonterminal lhs, Alternative alternative)
    {
        bool changed = false;

        foreach (nodeIndex, node; alternative.rhs)
        {
            auto nonterminal = cast(Nonterminal) symbolOf(node);

            if (nonterminal is null || isPredicate(nonterminal))
                continue;
            changed |= merge(this.followByNonterminal[nonterminal], followAfter(lhs, alternative, nodeIndex));
        }
        return changed;
    }

    private int[] followAfter(Nonterminal lhs, Alternative alternative, size_t nodeIndex)
    {
        auto suffix = alternative.rhs[nodeIndex + 1 .. $];
        auto tokens = firstOf(suffix);

        if (crossesLexicalBoundary(lhs, symbolOf(alternative.rhs[nodeIndex])))
            cast(void) merge(tokens, [separatorToken]);
        if (nullable(suffix))
            cast(void) merge(tokens, follow(lhs));
        return tokens;
    }

    private void checkLeftRecursion()
    {
        Nonterminal[][Nonterminal] leftCorners = null;

        foreach (rule; this.grammar.rules)
        {
            auto body = this.grammar.body(rule);

            foreach (alternative; body.alternatives)
                leftCorners[rule.lhs.nonterminal] ~= leftCornersOf(body.rhs(alternative));
        }
        foreach (rule; this.grammar.rules)
        {
            auto nonterminal = rule.lhs.nonterminal;
            Nonterminal[] pending = leftCorners.get(nonterminal, null).dup;
            Nonterminal[] visited = null;

            for (size_t pendingIndex = 0; pendingIndex < pending.length; ++pendingIndex)
            {
                auto candidate = pending[pendingIndex];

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

    private Nonterminal[] leftCornersOf(Node[] nodes)
    {
        Nonterminal[] result = null;

        foreach (node; nodes)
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
        foreach (rule; this.grammar.rules)
        {
            auto nonterminal = rule.lhs.nonterminal;

            if (isPredicate(nonterminal))
                continue;

            auto body = this.grammar.body(rule);
            int[] used = null;

            foreach (alternative; body.alternatives)
                assignDirector(rule, alternative, used);
            if (body.hasExit)
                assignOperatorExit(rule, used);
        }
    }

    private void assignOperatorExit(Rule rule, ref int[] used)
    {
        auto nonterminal = rule.lhs.nonterminal;
        auto body = this.grammar.body(rule);
        auto exitAlternative = body.exitAlternative;
        const lexicalTail = isLexicalTail(nonterminal) && !used.canFind(separatorToken);
        auto exit = assignTokens(follow(nonterminal), used, exitAlternative.position,
            lexicalTail ? Yes.suppressConflict : No.suppressConflict);

        // The operator's entry decision uses FIRST before selecting a body alternative.
        const entry = first(nonterminal);

        foreach (alternative; body.alternatives)
            this.directorByAlternative[alternative] = director(alternative)
                .filter!(token => entry.canFind(token)).array;
        if (lexicalTail)
            exit = follow(nonterminal).filter!(token => !entry.canFind(token)).array;
        this.directorByAlternative[exitAlternative] = exit;
    }

    private void assignDirector(Rule rule, Alternative alternative, ref int[] used)
    {
        auto rhs = this.grammar.body(rule).rhs(alternative);
        auto tokens = firstOf(rhs);

        if (nullable(rhs))
            cast(void) merge(tokens, follow(rule.lhs.nonterminal));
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
            if (remaining.empty)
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
