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
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : endToken, firstUserToken, separatorToken;
import gamma.parsgen.ell1.LexicalProperties : LexicalProperties;
import gamma.parsgen.ell1.OperatorPlausibility : checkOperators;
import gamma.util.Position : markError, Position;
import std.bitmanip : BitArray;
import std.range : empty;
import std.typecons : Flag, No, Yes;

/**
 * Computes the director sets required to generate an ELL(1) parser.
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
 * Gives the ELL(1) code generator access to grammar rules and director sets.
 */
public final class ParserModel
{
    private Grammar grammar_;

    private const(GrammarProperties) properties_;

    private const(LexicalProperties) lexicalProperties_;

    private Operator[const(Nonterminal)] operatorByNonterminal = null;

    private BitArray[const(Nonterminal)] exitSetByNonterminal = null;

    private size_t tokenCount;

    private BitArray[Symbol] firstSetBySymbol = null;

    private BitArray[Nonterminal] followSetByNonterminal = null;

    private BitArray[Nonterminal] initialFollowSetByNonterminal = null;

    private BitArray[Alternative] directorSetByAlternative = null;

    private BitArray[Node] followSetByNode = null;

    private bool valid_ = true;

    public this(Grammar grammar, Grammar plainGrammar,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals)
    in (grammar !is null && plainGrammar !is null)
    {
        this.grammar_ = grammar;
        this.properties_ = new GrammarProperties(plainGrammar, grammar.starredNonterminals);
        this.tokenCount = grammar.terminals.length + firstUserToken;

        foreach (rule; grammar.rules)
            collectOperators(rule.lhs.nonterminal, rule, rule.directNamedOperator);

        auto rulesByNonterminal = new Rule[grammar.nonterminals.length];

        foreach (nonterminal; grammar.nonterminals)
            rulesByNonterminal[nonterminal.index] = ruleOf(nonterminal);
        this.lexicalProperties_ = new LexicalProperties(grammar, this.properties, rulesByNonterminal,
            parsesLexicalNonterminals);
        this.valid_ = this.lexicalProperties.valid;

        computeFirstSets;
        computeFollowSets;
        computeDirectorSets;

        if (this.valid_)
            this.checkOperators(this.grammar_);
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

    private void computeFirstSets()
    {
        auto dependencies = new Nonterminal[][this.grammar_.nonterminals.length];
        auto firstSets = new BitArray[dependencies.length];

        void collectDependencies(Nonterminal nonterminal, Alternative alternative, ref BitArray firstSet)
        {
            foreach (node; alternative.rhs)
            {
                auto symbol = symbolOf(node);

                if (auto terminal = cast(Terminal) symbol)
                {
                    firstSet[terminal.index + firstUserToken] = true;
                    return;
                }
                if (!this.properties.isPredicate(symbol))
                    dependencies[nonterminal.index] ~= cast(Nonterminal) symbol;
                if (!this.properties.isNullable(symbol))
                    return;
            }
        }

        foreach (terminal; this.grammar_.terminals)
        {
            auto firstSet = emptyTokenSet;

            firstSet[terminal.index + firstUserToken] = true;
            this.firstSetBySymbol[terminal] = firstSet;
        }
        foreach (nonterminal; this.grammar_.nonterminals)
        {
            auto firstSet = emptyTokenSet;

            foreach (alternative; alternativesOf(nonterminal))
                collectDependencies(nonterminal, alternative, firstSet);
            firstSets[nonterminal.index] = firstSet;
        }
        propagateSets(firstSets, dependencies, Yes.rejectCycles);
        foreach (nonterminal; this.grammar_.nonterminals)
            this.firstSetBySymbol[nonterminal] = firstSets[nonterminal.index];
    }

    private void computeFollowSets()
    {
        auto dependencies = new Nonterminal[][this.grammar_.nonterminals.length];
        auto followSets = new BitArray[dependencies.length];
        auto nullableSuffixNodes = new Node[][dependencies.length];

        void collectDependencies(Nonterminal lhs, Alternative alternative)
        {
            auto suffixFirstSet = isRepetition(lhs) ? firstSet(lhs).dup : emptyTokenSet;
            bool nullableSuffix = true;

            foreach_reverse (node; alternative.rhs)
            {
                auto symbol = symbolOf(node);
                auto nonterminal = cast(Nonterminal) symbol;
                auto nodeFollowSet = suffixFirstSet.dup;

                if (this.lexicalProperties.crossesLexicalBoundary(lhs, symbol))
                    nodeFollowSet[separatorToken] = true;
                this.followSetByNode[node] = nodeFollowSet;
                if (nullableSuffix)
                    nullableSuffixNodes[lhs.index] ~= node;
                if (nonterminal !is null && !this.properties.isPredicate(nonterminal))
                {
                    if (nullableSuffix)
                        dependencies[nonterminal.index] ~= lhs;
                    followSets[nonterminal.index] |= nodeFollowSet;
                }
                if (!this.properties.isNullable(symbol))
                {
                    suffixFirstSet[] = false;
                    nullableSuffix = false;
                }
                suffixFirstSet |= this.firstSetBySymbol[symbol];
            }
        }

        foreach (nonterminal; this.grammar_.nonterminals)
            followSets[nonterminal.index] = emptyTokenSet;
        followSets[this.grammar_.startSymbol.index][endToken] = true;
        foreach (lhs; this.grammar_.nonterminals)
            foreach (alternative; alternativesOf(lhs))
                collectDependencies(lhs, alternative);

        foreach (nonterminal; this.grammar_.nonterminals)
            this.initialFollowSetByNonterminal[nonterminal] = followSets[nonterminal.index].dup;
        propagateSets(followSets, dependencies, No.rejectCycles);
        foreach (nonterminal; this.grammar_.nonterminals)
        {
            auto followSet = followSets[nonterminal.index];

            this.followSetByNonterminal[nonterminal] = followSet;
            foreach (node; nullableSuffixNodes[nonterminal.index])
                this.followSetByNode[node] |= followSet;
        }
    }

    /**
     * Gives overlapping lookaheads to the earlier alternative
     * and diagnoses alternatives that lose some or all of their lookaheads.
     */
    private void computeDirectorSets()
    {
        BitArray used = BitArray();

        BitArray assignTokens(const BitArray tokens, Position position,
            Flag!"suppressConflict" suppressConflict = No.suppressConflict)
        {
            auto remaining = tokens - used;

            reportShadowedTokens(tokens, remaining, position, suppressConflict);
            used |= tokens;

            return remaining;
        }

        void assignOperatorExit(Nonterminal nonterminal)
        {
            // The operator's entry decision uses FIRST before selecting a body alternative.
            const entryFirstSet = firstSet(nonterminal);
            const lexicalTail = this.lexicalProperties.isLexicalTail(nonterminal) && !used[separatorToken];
            auto exitSet = assignTokens(followSet(nonterminal), operatorOf(nonterminal).position,
                lexicalTail ? Yes.suppressConflict : No.suppressConflict);

            foreach (alternative; ruleOf(nonterminal).alternatives)
                this.directorSetByAlternative[alternative] &= entryFirstSet;
            if (lexicalTail)
                exitSet = followSet(nonterminal) - entryFirstSet;
            this.exitSetByNonterminal[nonterminal] = exitSet;
        }

        foreach (nonterminal; this.grammar_.nonterminals)
        {
            auto rule = ruleOf(nonterminal);

            if (rule is null || this.properties.isPredicate(nonterminal))
                continue;

            used = emptyTokenSet;

            foreach (alternative; rule.alternatives)
            {
                const directorSet = firstSetOf(alternative.rhs, this.followSetByNonterminal[nonterminal]);

                this.directorSetByAlternative[alternative] = assignTokens(directorSet, alternative.position);
            }
            if (isOption(nonterminal) || isRepetition(nonterminal))
                assignOperatorExit(nonterminal);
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

        foreach (nonterminal; this.grammar_.nonterminals)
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

    private void reportShadowedTokens(const BitArray tokens, const BitArray remaining, Position position,
        Flag!"suppressConflict" suppressConflict)
    {
        import log : warn;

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
    }

    public bool valid() const
    {
        return this.valid_;
    }

    public const(BitArray) firstSet(Alternative alternative)
    {
        return firstSetOf(alternative.rhs, emptyTokenSet);
    }

    public const(BitArray) firstSet(Node node)
    {
        return firstSet(symbolOf(node));
    }

    public const(BitArray) firstSet(Symbol symbol) const
    {
        return this.firstSetBySymbol.get(symbol, emptyTokenSet);
    }

    private BitArray firstSetOf(Node[] nodes, const BitArray continuation)
    {
        auto tokens = emptyTokenSet;

        foreach (node; nodes)
        {
            auto symbol = symbolOf(node);

            tokens |= this.firstSetBySymbol[symbol];
            if (!this.properties.isNullable(symbol))
                return tokens;
        }
        tokens |= continuation;
        return tokens;
    }

    public const(BitArray) followSet(Nonterminal nonterminal) const
    {
        return this.followSetByNonterminal.get(nonterminal, emptyTokenSet);
    }

    /**
     * Returns the FOLLOW tokens collected before propagating each rule's LHS
     * FOLLOW set to RHS nonterminals followed by a nullable suffix.
     */
    package const(BitArray) initialFollowSet(Nonterminal nonterminal) const
    {
        return this.initialFollowSetByNonterminal.get(nonterminal, emptyTokenSet);
    }

    public const(BitArray) followSet(Node node) const
    {
        return this.followSetByNode.get(node, emptyTokenSet);
    }

    public const(BitArray) directorSet(const Alternative alternative) const
    {
        return this.directorSetByAlternative.get(alternative, emptyTokenSet);
    }

    public const(BitArray) exitSet(const Nonterminal nonterminal) const
    {
        return this.exitSetByNonterminal.get(nonterminal, emptyTokenSet);
    }

    private Alternative[] alternativesOf(Nonterminal nonterminal)
    {
        auto rule = ruleOf(nonterminal);

        return rule is null ? null : rule.alternatives;
    }

    public bool isOption(const Nonterminal nonterminal) const
    {
        return cast(const Option) operatorOf(nonterminal) !is null;
    }

    public bool isRepetition(const Nonterminal nonterminal) const
    {
        return cast(const Repetition) operatorOf(nonterminal) !is null;
    }

    public bool isAnonymous(const Nonterminal nonterminal) const
    {
        import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;

        return operatorOf(nonterminal) !is null && cast(const AnonymousNonterminal) nonterminal !is null;
    }

    /**
     * Returns the original body rule associated with a parser procedure.
     */
    public inout(Rule) ruleOf(const Nonterminal nonterminal) inout
    {
        if (auto operator = operatorOf(nonterminal))
            return operator.rule;
        return this.grammar_.ruleOf(nonterminal);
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

    /**
     * Returns the symbol represented by a grammar occurrence.
     */
    public Symbol symbolOf(Node node) const
    {
        import gamma.parsgen.ell1.LexicalProperties : symbol;

        return node.symbol;
    }

    package BitArray emptyTokenSet() const
    {
        BitArray tokens;

        tokens.length = this.tokenCount;
        return tokens;
    }

    package const(GrammarProperties) properties() const
    {
        return this.properties_;
    }

    package const(LexicalProperties) lexicalProperties() const
    {
        return this.lexicalProperties_;
    }

    package inout(Grammar) grammar() inout
    {
        return this.grammar_;
    }
}
