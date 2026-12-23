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
import gamma.util.Position : markError, Position;
import std.algorithm : canFind;
import std.bitmanip : BitArray;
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
    private size_t tokenCount;
    private BitArray[Symbol] firstBySymbol;
    private BitArray[Nonterminal] followByNonterminal;
    private BitArray[Alternative] directorByAlternative;
    private BitArray[Node] followByOccurrence;
    private bool valid_ = true;
    private LexicalAnalysis lexical;

    public this(LoweredGrammar grammar,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals)
    in (grammar.grammar !is null && grammar.isPlain)
    {
        this.grammar = grammar;
        this.properties = new GrammarProperties(this.grammar, this.grammar.starredNonterminals);
        this.tokenCount = grammar.terminals.length + firstUserToken;
        foreach (terminal; this.grammar.terminals)
        {
            auto first = emptyTokenSet;

            first[terminal.index + firstUserToken] = true;
            this.firstBySymbol[terminal] = first;
        }
        foreach (nonterminal; this.grammar.nonterminals)
        {
            this.firstBySymbol[nonterminal] = emptyTokenSet;
            this.followByNonterminal[nonterminal] = emptyTokenSet;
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

    package BitArray emptyTokenSet() const
    {
        BitArray tokens = BitArray();

        tokens.length = this.tokenCount;
        return tokens;
    }

    public BitArray first(Symbol symbol) const
    {
        return this.firstBySymbol.get(symbol, emptyTokenSet).dup;
    }

    public BitArray first(Node node)
    {
        return first(symbolOf(node));
    }

    public BitArray first(Alternative alternative)
    {
        return firstOf(alternative.rhs);
    }

    public BitArray follow(Nonterminal nonterminal) const
    {
        return this.followByNonterminal.get(nonterminal, emptyTokenSet).dup;
    }

    public BitArray follow(Node occurrence) const
    {
        return this.followByOccurrence.get(occurrence, emptyTokenSet).dup;
    }

    public BitArray director(const Alternative alternative) const
    {
        return this.directorByAlternative.get(alternative, emptyTokenSet).dup;
    }

    /** Returns the symbol of a plain grammar occurrence. */
    public Symbol symbolOf(Node node)
    {
        auto occurrence = cast(SymbolNode) node;

        assert(occurrence !is null);
        return occurrence.symbol;
    }

    public BitArray exitDirector(const Nonterminal nonterminal) const
    {
        if (this.grammar.ruleOf(nonterminal) is null)
            return emptyTokenSet;

        const restoredRule = this.grammar.restoredRule(nonterminal);

        return restoredRule.hasExit ? director(restoredRule.exitAlternative) : emptyTokenSet;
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

    private BitArray firstOf(Node[] nodes)
    {
        auto tokens = emptyTokenSet;

        foreach (node; nodes)
        {
            auto symbol = symbolOf(node);

            tokens |= this.firstBySymbol[symbol];
            if (!this.properties.isNullable(symbol))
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
            {
                auto nonterminal = rule.lhs.nonterminal;
                const oldCount = this.firstBySymbol[nonterminal].count;

                foreach (alternative; rule.alternatives)
                    this.firstBySymbol[nonterminal] |= first(alternative);
                changed |= this.firstBySymbol[nonterminal].count != oldCount;
            }
        }
    }

    private void computeFollow()
    {
        auto startFollow = emptyTokenSet;
        auto rules = this.grammar.rules;
        bool changed = true;

        startFollow[endToken] = true;
        this.followByNonterminal[this.grammar.startSymbol] = startFollow;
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
            const oldCount = this.followByNonterminal[nonterminal].count;

            this.followByNonterminal[nonterminal] |= followAfter(lhs, alternative, nodeIndex);
            changed |= this.followByNonterminal[nonterminal].count != oldCount;
        }
        return changed;
    }

    private BitArray followAfter(Nonterminal lhs, Alternative alternative, size_t nodeIndex)
    {
        auto suffix = alternative.rhs[nodeIndex + 1 .. $];
        auto tokens = firstOf(suffix);

        if (crossesLexicalBoundary(lhs, symbolOf(alternative.rhs[nodeIndex])))
            tokens[separatorToken] = true;
        if (nullable(suffix))
            tokens |= this.followByNonterminal[lhs];
        return tokens;
    }

    private void checkLeftRecursion()
    {
        Nonterminal[][Nonterminal] leftCorners = null;

        foreach (rule; this.grammar.rules)
        {
            auto restoredRule = this.grammar.restoredRule(rule);

            foreach (alternative; restoredRule.entryAlternatives)
                leftCorners[rule.lhs.nonterminal] ~= leftCornersOf(restoredRule.bodyNodes(alternative));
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

            auto restoredRule = this.grammar.restoredRule(rule);
            auto used = emptyTokenSet;

            foreach (alternative; restoredRule.entryAlternatives)
                assignDirector(rule, alternative, used);
            if (restoredRule.hasExit)
                assignOperatorExit(rule, used);
        }
    }

    private void assignOperatorExit(Rule rule, ref BitArray used)
    {
        auto nonterminal = rule.lhs.nonterminal;
        auto restoredRule = this.grammar.restoredRule(rule);
        auto exitAlternative = restoredRule.exitAlternative;
        const lexicalTail = isLexicalTail(nonterminal) && !used[separatorToken];
        auto exit = assignTokens(follow(nonterminal), used, exitAlternative.position,
            lexicalTail ? Yes.suppressConflict : No.suppressConflict);

        // The operator's entry decision uses FIRST before selecting a body alternative.
        const entry = first(nonterminal);

        foreach (alternative; restoredRule.entryAlternatives)
            this.directorByAlternative[alternative] &= entry;
        if (lexicalTail)
            exit = follow(nonterminal) - entry;
        this.directorByAlternative[exitAlternative] = exit;
    }

    private void assignDirector(Rule rule, Alternative alternative, ref BitArray used)
    {
        auto rhs = this.grammar.restoredRule(rule).bodyNodes(alternative);
        auto tokens = firstOf(rhs);

        if (nullable(rhs))
            tokens |= this.followByNonterminal[rule.lhs.nonterminal];
        this.directorByAlternative[alternative] = assignTokens(tokens, used, alternative.position);
    }

    private BitArray assignTokens(const BitArray tokens, ref BitArray used, Position position,
        Flag!"suppressConflict" suppressConflict = No.suppressConflict)
    {
        import log : warn;

        auto remaining = tokens - used;

        if (!suppressConflict && remaining != tokens)
        {
            if (remaining.bitsSet.empty)
            {
                position.markError("alternative completely shadowed");
                this.valid_ = false;
            }
            else
                warn!"alternative partially shadowed\n%s"(position);
        }
        used |= tokens;
        return remaining;
    }
}
