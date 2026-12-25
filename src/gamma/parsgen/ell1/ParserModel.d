module gamma.parsgen.ell1.ParserModel;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.hyper.Operator : directNamedOperator, Operator;
import gamma.grammar.hyper.Option : Option;
import gamma.grammar.hyper.Repetition : Repetition;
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

/**
 * Computes the predictive decisions required to generate an ELL(1) parser.
 */
public ParserModel generateParser(Grammar grammar,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals,
    Grammar plainGrammar = null)
{
    import std.exception : enforce;

    auto parserModel = new ParserModel(grammar, parsesLexicalNonterminals, plainGrammar);

    enforce(parserModel.valid, "invalid ELL(1) grammar");

    return parserModel;
}

/**
 * Gives the ELL(1) code generator access to grammar rules and predictive decisions.
 */
public final class ParserModel
{
    private Grammar grammar;

    private GrammarProperties properties;

    private Operator[const(Nonterminal)] operatorByNonterminal = null;

    private BitArray[const(Nonterminal)] exitByNonterminal = null;

    private size_t tokenCount;

    private BitArray[Symbol] firstBySymbol = null;

    private BitArray[Nonterminal] followByNonterminal = null;

    private BitArray[Alternative] directorByAlternative = null;

    private BitArray[Node] followByOccurrence = null;

    private bool valid_ = true;

    private LexicalAnalysis lexical;

    public this(Grammar grammar,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals,
        Grammar plainGrammar = null)
    in (grammar !is null)
    {
        import gamma.grammar.hyper.EBNFConverter : convert;

        this.grammar = grammar;
        this.properties = new GrammarProperties(plainGrammar is null
                ? (grammar.isPlain ? grammar
                    : grammar.convert) : plainGrammar,
            grammar.starredNonterminals);
        foreach (rule; grammar.rules)
            collectRule(rule.lhs.nonterminal, rule, rule.directNamedOperator);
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
        this.lexical = new LexicalAnalysis(this.grammar, this,
            parsesLexicalNonterminals);
        this.valid_ = this.lexical.valid;
        computeFirst;
        computeFollow;
        checkLeftRecursion;
        computeDirectors;
        if (this.valid_)
            warnOperators(this.grammar, this);
    }

    /** Returns the original body rule associated with a parser procedure. */
    public inout(Rule) ruleOf(const Nonterminal nonterminal) inout
    {
        if (auto operator = operatorOf(nonterminal))
            return operator.rule;
        return this.grammar.ruleOf(nonterminal);
    }

    /** Returns the original operator, if the procedure implements one. */
    public inout(Operator) operatorOf(const Nonterminal nonterminal) inout
    {
        if (auto operator = nonterminal in this.operatorByNonterminal)
            return *operator;
        return null;
    }

    public bool hasExit(const Nonterminal nonterminal) const
    {
        auto operator = operatorOf(nonterminal);

        return cast(const Option) operator !is null || cast(Repetition) operator !is null;
    }

    public bool repeats(const Nonterminal nonterminal) const
    {
        return cast(const Repetition) operatorOf(nonterminal) !is null;
    }

    public bool isAnonymous(const Nonterminal nonterminal) const
    {
        import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;

        return operatorOf(nonterminal) !is null && cast(const AnonymousNonterminal) nonterminal !is null;
    }

    private void collectRule(Nonterminal nonterminal, Rule rule, Operator operator)
    {
        if (operator !is null)
        {
            this.operatorByNonterminal[nonterminal] = operator;
            rule = operator.rule;
        }
        foreach (alternative; rule.alternatives)
            foreach (node; alternative.rhs)
                if (auto child = cast(Operator) node)
                    collectRule(child.rule.lhs.nonterminal, child.rule, child);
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
        return ruleOf(nonterminal) !is null && !isPredicate(nonterminal)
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

    /** Returns the symbol represented by a grammar occurrence. */
    public Symbol symbolOf(Node node)
    {
        if (auto operator = cast(Operator) node)
            return operator.rule.lhs.nonterminal;

        auto occurrence = cast(SymbolNode) node;

        assert(occurrence !is null);
        return occurrence.symbol;
    }

    public BitArray exitDirector(const Nonterminal nonterminal) const
    {
        return this.exitByNonterminal.get(nonterminal, emptyTokenSet).dup;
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
        auto nonterminals = this.grammar.nonterminals;
        bool changed = true;

        while (changed)
        {
            changed = false;
            foreach (nonterminal; nonterminals)
            {
                auto rule = ruleOf(nonterminal);

                if (rule is null)
                    continue;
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
        auto nonterminals = this.grammar.nonterminals;
        bool changed = true;

        startFollow[endToken] = true;
        this.followByNonterminal[this.grammar.startSymbol] = startFollow;
        while (changed)
        {
            changed = false;
            foreach (nonterminal; nonterminals)
                if (auto rule = ruleOf(nonterminal))
                    foreach (alternative; rule.alternatives)
                        changed |= propagateFollow(nonterminal, alternative);
        }
    }

    private bool propagateFollow(Nonterminal lhs, Alternative alternative)
    {
        auto following = follow(lhs);
        bool changed = false;

        if (repeats(lhs))
            following |= this.firstBySymbol[lhs];
        foreach_reverse (occurrence; alternative.rhs)
        {
            auto symbol = symbolOf(occurrence);
            auto tokens = following.dup;
            auto nonterminal = cast(Nonterminal) symbol;

            if (crossesLexicalBoundary(lhs, symbol))
                tokens[separatorToken] = true;
            this.followByOccurrence[occurrence] = tokens;
            if (nonterminal !is null && !isPredicate(nonterminal))
            {
                const oldCount = this.followByNonterminal[nonterminal].count;

                this.followByNonterminal[nonterminal] |= tokens;
                changed |= this.followByNonterminal[nonterminal].count != oldCount;
            }
            if (!isNullable(symbol))
                following[] = false;
            following |= this.firstBySymbol[symbol];
        }
        return changed;
    }

    private void checkLeftRecursion()
    {
        Nonterminal[][Nonterminal] leftCorners = null;

        foreach (nonterminal; this.grammar.nonterminals)
            if (auto rule = ruleOf(nonterminal))
                foreach (alternative; rule.alternatives)
                    leftCorners[nonterminal] ~= leftCornersOf(alternative.rhs);
        foreach (nonterminal; this.grammar.nonterminals)
            if (isLeftRecursive(nonterminal, leftCorners))
            {
                ruleOf(nonterminal).lhs.position.markError("left recursion");
                this.valid_ = false;
            }
    }

    private bool isLeftRecursive(Nonterminal nonterminal, Nonterminal[][Nonterminal] leftCorners)
    {
        Nonterminal[] pending = leftCorners.get(nonterminal, null).dup;
        Nonterminal[] visited = null;

        for (size_t pendingIndex = 0; pendingIndex < pending.length; ++pendingIndex)
        {
            auto candidate = pending[pendingIndex];

            if (candidate == nonterminal)
                return true;
            if (!visited.canFind(candidate))
            {
                visited ~= candidate;
                pending ~= leftCorners.get(candidate, null);
            }
        }
        return false;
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
        foreach (nonterminal; this.grammar.nonterminals)
        {
            auto rule = ruleOf(nonterminal);

            if (rule is null || isPredicate(nonterminal))
                continue;

            auto used = emptyTokenSet;

            foreach (alternative; rule.alternatives)
                assignDirector(nonterminal, alternative, used);
            if (hasExit(nonterminal))
                assignOperatorExit(nonterminal, used);
        }
    }

    private void assignOperatorExit(Nonterminal nonterminal, ref BitArray used)
    {
        const lexicalTail = isLexicalTail(nonterminal) && !used[separatorToken];
        auto exit = assignTokens(follow(nonterminal), used, operatorOf(nonterminal).position,
            lexicalTail ? Yes.suppressConflict : No.suppressConflict);

        // The operator's entry decision uses FIRST before selecting a body alternative.
        const entry = first(nonterminal);

        foreach (alternative; ruleOf(nonterminal).alternatives)
            this.directorByAlternative[alternative] &= entry;
        if (lexicalTail)
            exit = follow(nonterminal) - entry;
        this.exitByNonterminal[nonterminal] = exit;
    }

    private void assignDirector(Nonterminal nonterminal, Alternative alternative, ref BitArray used)
    {
        auto rhs = alternative.rhs;
        auto tokens = firstOf(rhs);

        if (nullable(rhs))
            tokens |= this.followByNonterminal[nonterminal];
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
