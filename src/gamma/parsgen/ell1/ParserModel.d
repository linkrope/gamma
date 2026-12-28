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
import gamma.parsgen.ell1.OperatorPlausibility : checkOperators;
import gamma.util.Position : markError, Position;
import std.bitmanip : BitArray;
import std.range : empty;
import std.typecons : Flag, No, Yes;

/**
 * Computes the predictive decisions required to generate an ELL(1) parser.
 * Uses the supplied plain grammar to compute grammar properties.
 */
public ParserModel generateParser(Grammar grammar, Grammar plainGrammar,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
{
    import std.exception : enforce;

    auto parserModel = new ParserModel(grammar, plainGrammar, parsesLexicalNonterminals);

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

    private BitArray[const(Nonterminal)] exitSetByNonterminal = null;

    private size_t tokenCount;

    private BitArray[Symbol] firstSetBySymbol = null;

    private BitArray[Nonterminal] followSetByNonterminal = null;

    private BitArray[Nonterminal] initialFollowSetByNonterminal = null;

    private BitArray[Alternative] directorSetByAlternative = null;

    private BitArray[Node] followSetByOccurrence = null;

    private bool valid_ = true;

    private LexicalAnalysis lexical;

    public this(Grammar grammar, Grammar plainGrammar,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals)
    in (grammar !is null)
    in (plainGrammar !is null)
    {
        this.grammar = grammar;
        this.properties = new GrammarProperties(plainGrammar, grammar.starredNonterminals);
        foreach (rule; grammar.rules)
            collectOperators(rule.lhs.nonterminal, rule, rule.directNamedOperator);
        this.tokenCount = grammar.terminals.length + firstUserToken;

        this.lexical = new LexicalAnalysis(this.grammar, this, parsesLexicalNonterminals);
        this.valid_ = this.lexical.valid;

        computeFirstSets;
        computeFollowSets;
        computeDirectorSets;
        if (this.valid_)
            this.checkOperators(this.grammar);
    }

    private void computeFirstSets()
    {
        auto dependencies = new Nonterminal[][this.grammar.nonterminals.length];
        auto firstSets = new BitArray[dependencies.length];

        foreach (terminal; this.grammar.terminals)
        {
            auto firstSet = emptyTokenSet;

            firstSet[terminal.index + firstUserToken] = true;
            this.firstSetBySymbol[terminal] = firstSet;
        }
        foreach (nonterminal; this.grammar.nonterminals)
        {
            auto firstSet = emptyTokenSet;

            foreach (alternative; alternativesOf(nonterminal))
                collectFirstDependencies(alternative, firstSet, dependencies[nonterminal.index]);
            firstSets[nonterminal.index] = firstSet;
        }
        propagateSets(firstSets, dependencies, Yes.rejectCycles);
        foreach (nonterminal; this.grammar.nonterminals)
            this.firstSetBySymbol[nonterminal] = firstSets[nonterminal.index];
    }

    private void computeFollowSets()
    {
        auto dependencies = new Nonterminal[][this.grammar.nonterminals.length];
        auto followSets = new BitArray[dependencies.length];
        auto nullableSuffixOccurrences = new Node[][dependencies.length];

        foreach (nonterminal; this.grammar.nonterminals)
            followSets[nonterminal.index] = emptyTokenSet;
        followSets[this.grammar.startSymbol.index][endToken] = true;
        foreach (lhs; this.grammar.nonterminals)
            foreach (alternative; alternativesOf(lhs))
                collectFollowDependencies(lhs, alternative, dependencies, followSets,
                    nullableSuffixOccurrences[lhs.index]);

        foreach (nonterminal; this.grammar.nonterminals)
            this.initialFollowSetByNonterminal[nonterminal] = followSets[nonterminal.index].dup;
        propagateSets(followSets, dependencies, No.rejectCycles);
        foreach (nonterminal; this.grammar.nonterminals)
        {
            auto followSet = followSets[nonterminal.index];

            this.followSetByNonterminal[nonterminal] = followSet;
            foreach (occurrence; nullableSuffixOccurrences[nonterminal.index])
                this.followSetByOccurrence[occurrence] |= followSet;
        }
    }

    /**
     * Gives overlapping lookaheads to the earlier alternative and diagnoses
     * alternatives that lose some or all of their lookaheads.
     */
    private void computeDirectorSets()
    {
        foreach (nonterminal; this.grammar.nonterminals)
        {
            auto rule = ruleOf(nonterminal);

            if (rule is null || isPredicate(nonterminal))
                continue;

            auto used = emptyTokenSet;

            foreach (alternative; rule.alternatives)
                assignDirectorSet(nonterminal, alternative, used);
            if (hasExit(nonterminal))
                assignOperatorExit(nonterminal, used);
        }
    }

    private void collectOperators(Nonterminal nonterminal, Rule rule, Operator enclosingOperator)
    {
        if (enclosingOperator !is null)
        {
            this.operatorByNonterminal[nonterminal] = enclosingOperator;
            rule = enclosingOperator.rule;
        }
        foreach (alternative; rule.alternatives)
            foreach (node; alternative.rhs)
                if (auto operator = cast(Operator) node)
                    collectOperators(operator.rule.lhs.nonterminal, operator.rule, operator);
    }

    private void collectFirstDependencies(Alternative alternative, ref BitArray firstSet,
        ref Nonterminal[] dependencies)
    {
        foreach (node; alternative.rhs)
        {
            auto symbol = symbolOf(node);

            if (auto terminal = cast(Terminal) symbol)
            {
                firstSet[terminal.index + firstUserToken] = true;
                return;
            }
            if (!isPredicate(symbol))
                dependencies ~= cast(Nonterminal) symbol;
            if (!isNullable(symbol))
                return;
        }
    }

    private void collectFollowDependencies(Nonterminal lhs, Alternative alternative, Nonterminal[][] dependencies,
        BitArray[] followSets, ref Node[] nullableSuffixOccurrences)
    {
        auto suffixFirstSet = repeats(lhs) ? firstSet(lhs) : emptyTokenSet;
        bool nullableSuffix = true;

        foreach_reverse (occurrence; alternative.rhs)
        {
            auto symbol = symbolOf(occurrence);
            auto nonterminal = cast(Nonterminal) symbol;
            auto occurrenceFollowSet = suffixFirstSet.dup;

            if (crossesLexicalBoundary(lhs, symbol))
                occurrenceFollowSet[separatorToken] = true;
            this.followSetByOccurrence[occurrence] = occurrenceFollowSet;
            if (nullableSuffix)
                nullableSuffixOccurrences ~= occurrence;
            if (nonterminal !is null && !isPredicate(nonterminal))
            {
                if (nullableSuffix)
                    dependencies[nonterminal.index] ~= lhs;
                followSets[nonterminal.index] |= occurrenceFollowSet;
            }
            if (!isNullable(symbol))
            {
                suffixFirstSet[] = false;
                nullableSuffix = false;
            }
            suffixFirstSet |= this.firstSetBySymbol[symbol];
        }
    }

    /**
     * Unions the sets reachable along dependency edges. Each strongly connected
     * component shares its root's set once all its outgoing edges are processed.
     */
    private void propagateSets(BitArray[] sets, Nonterminal[][] dependencies, Flag!"rejectCycles" rejectCycles)
    {
        import std.algorithm : min;

        enum finished = size_t.max;
        auto lowestDepth = new size_t[sets.length];
        auto stack = new Nonterminal[sets.length];
        size_t top = 0;

        void visit(Nonterminal nonterminal)
        {
            const index = nonterminal.index;

            stack[top++] = nonterminal;
            const depth = top;

            lowestDepth[index] = depth;
            foreach (dependency; dependencies[index])
            {
                if (lowestDepth[dependency.index] == 0)
                    visit(dependency);
                lowestDepth[index] = min(lowestDepth[index], lowestDepth[dependency.index]);
                sets[index] |= sets[dependency.index];
            }
            if (lowestDepth[index] != depth)
                return;

            auto component = stack[depth - 1 .. top];

            if (rejectCycles)
                checkLeftRecursion(nonterminal, component, dependencies[index]);
            foreach (member; component)
            {
                sets[member.index] = sets[index];
                lowestDepth[member.index] = finished;
            }
            top = depth - 1;
        }

        foreach (nonterminal; this.grammar.nonterminals)
            if (lowestDepth[nonterminal.index] == 0)
                visit(nonterminal);
    }

    private void checkLeftRecursion(Nonterminal root, Nonterminal[] component, Nonterminal[] dependencies)
    {
        import std.algorithm : canFind;
        import std.format : format;

        if (component.length > 1 || dependencies.canFind(root))
        {
            ruleOf(root).lhs.position.markError(format!"left recursion over nonterminals: %-(%s, %)"(component));
            this.valid_ = false;
        }
    }

    private void assignDirectorSet(Nonterminal nonterminal, Alternative alternative, ref BitArray used)
    {
        auto directorSet = firstSetOf(alternative.rhs, this.followSetByNonterminal[nonterminal]);

        this.directorSetByAlternative[alternative] = assignTokens(directorSet, used, alternative.position);
    }

    private void assignOperatorExit(Nonterminal nonterminal, ref BitArray used)
    {
        const lexicalTail = isLexicalTail(nonterminal) && !used[separatorToken];
        auto exitSet = assignTokens(followSet(nonterminal), used, operatorOf(nonterminal).position,
            lexicalTail ? Yes.suppressConflict : No.suppressConflict);

        // The operator's entry decision uses FIRST before selecting a body alternative.
        const entryFirstSet = firstSet(nonterminal);

        foreach (alternative; ruleOf(nonterminal).alternatives)
            this.directorSetByAlternative[alternative] &= entryFirstSet;
        if (lexicalTail)
            exitSet = followSet(nonterminal) - entryFirstSet;
        this.exitSetByNonterminal[nonterminal] = exitSet;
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

    public bool valid() const
    {
        return this.valid_;
    }

    public BitArray firstSet(Alternative alternative)
    {
        return firstSetOf(alternative.rhs, emptyTokenSet);
    }

    public BitArray firstSet(Node node)
    {
        return firstSet(symbolOf(node));
    }

    public BitArray firstSet(Symbol symbol) const
    {
        return this.firstSetBySymbol.get(symbol, emptyTokenSet).dup;
    }

    private BitArray firstSetOf(Node[] nodes, const BitArray continuation)
    {
        auto tokens = emptyTokenSet;

        foreach (node; nodes)
        {
            auto symbol = symbolOf(node);

            tokens |= this.firstSetBySymbol[symbol];
            if (!isNullable(symbol))
                return tokens;
        }
        tokens |= continuation;
        return tokens;
    }

    public BitArray followSet(Nonterminal nonterminal) const
    {
        return this.followSetByNonterminal.get(nonterminal, emptyTokenSet).dup;
    }

    /**
     * Returns the FOLLOW tokens contributed directly by occurrences, before
     * propagation through the callers of a rule.
     */
    package BitArray initialFollowSet(Nonterminal nonterminal) const
    {
        return this.initialFollowSetByNonterminal.get(nonterminal, emptyTokenSet).dup;
    }

    public BitArray followSet(Node occurrence) const
    {
        return this.followSetByOccurrence.get(occurrence, emptyTokenSet).dup;
    }

    public BitArray directorSet(const Alternative alternative) const
    {
        return this.directorSetByAlternative.get(alternative, emptyTokenSet).dup;
    }

    public BitArray exitSet(const Nonterminal nonterminal) const
    {
        return this.exitSetByNonterminal.get(nonterminal, emptyTokenSet).dup;
    }

    /** Returns whether a nonterminal requires a generated parser procedure. */
    public bool isGenerated(Nonterminal nonterminal)
    {
        return ruleOf(nonterminal) !is null && !isPredicate(nonterminal)
            && this.properties.isProductive(nonterminal) && this.properties.isReachable(nonterminal);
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

    /**
     * Returns the original body rule associated with a parser procedure.
     */
    public inout(Rule) ruleOf(const Nonterminal nonterminal) inout
    {
        if (auto operator = operatorOf(nonterminal))
            return operator.rule;
        return this.grammar.ruleOf(nonterminal);
    }

    private Alternative[] alternativesOf(Nonterminal nonterminal)
    {
        auto rule = ruleOf(nonterminal);

        return rule is null ? null : rule.alternatives;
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

    /**
     * Returns the original operator, if the procedure implements one.
     */
    public inout(Operator) operatorOf(const Nonterminal nonterminal) inout
    {
        if (auto operator = nonterminal in this.operatorByNonterminal)
            return *operator;
        return null;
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

    package BitArray emptyTokenSet() const
    {
        BitArray tokens;

        tokens.length = this.tokenCount;
        return tokens;
    }

}
