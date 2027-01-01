module gamma.parsgen.ell1.Recovery;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : endToken, separatorToken;
import gamma.parsgen.ell1.ParserModel : ParserModel;
import std.bitmanip : BitArray;
import std.range : back, empty, popBack;

/**
 * Computes synchronization sets (tokens that stop skipping), expected sets (tokens reported in diagnostics),
 * and terminating default alternatives (used when no alternative matches) for error recovery.
 */
public final class Recovery
{
    private ParserModel parserModel;

    private BitArray[Node] synchronizationSetByNode = null;

    private BitArray[Nonterminal] synchronizationSetByNonterminal = null;

    private BitArray[Nonterminal] expectedSetByNonterminal = null;

    private Alternative[Nonterminal] defaultByNonterminal = null;

    package this(ParserModel parserModel)
    {
        this.parserModel = parserModel;

        auto grammar = this.parserModel.grammar;

        foreach (nonterminal; grammar.nonterminals)
            if (!isAnonymous(nonterminal)
                && parserModel.ruleOf(nonterminal) !is null
                && !parserModel.properties.isPredicate(nonterminal)
                && !parserModel.properties.isUseless(nonterminal))
            {
                auto recoverySeed = parserModel.emptyTokenSet;

                recoverySeed[endToken] = nonterminal == grammar.startSymbol;
                computeSets(nonterminal, recoverySeed);
            }
        computeDefaults(grammar);
    }

    private BitArray computeSets(Nonterminal nonterminal, const BitArray recoverySeed)
    {
        const firstSet = this.parserModel.firstSet(nonterminal);
        const isOption = this.parserModel.isOption(nonterminal);
        const isRepetition = this.parserModel.isRepetition(nonterminal);
        const continuation = isRepetition ? firstSet : this.parserModel.emptyTokenSet;

        foreach (alternative; this.parserModel.ruleOf(nonterminal).alternatives)
            computeAlternativeSets(nonterminal, alternative.rhs, recoverySeed, continuation);

        auto synchronizationSet = recoverySeed | firstSet;

        this.synchronizationSetByNonterminal[nonterminal] = synchronizationSet.dup;
        this.expectedSetByNonterminal[nonterminal] = (isAnonymous(nonterminal) && (isOption || isRepetition))
            ? firstSet | this.parserModel.initialFollowSet(nonterminal) : firstSet.dup;
        return synchronizationSet;
    }

    private void computeAlternativeSets(Nonterminal nonterminal, Node[] nodes,
        const BitArray recoverySeed, const BitArray continuation)
    {
        auto tokens = recoverySeed | continuation;

        foreach_reverse (node; nodes)
        {
            auto symbol = this.parserModel.symbolOf(node);

            if (auto terminal = cast(Terminal) symbol)
            {
                tokens |= this.parserModel.firstSet(terminal);
                this.synchronizationSetByNode[node] = tokens.dup;
            }
            else if (auto child = cast(Nonterminal) symbol)
            {
                if (this.parserModel.ruleOf(child) is null
                    || this.parserModel.properties.isPredicate(child)
                    || this.parserModel.properties.isUseless(child))
                    continue;

                if (isAnonymous(child))
                {
                    tokens = computeSets(child, tokens);
                    continue;
                }

                if (this.parserModel.lexicalProperties.crossesLexicalBoundary(nonterminal, child))
                    tokens[separatorToken] = true;
                this.synchronizationSetByNode[node] = tokens.dup;
                tokens |= this.parserModel.firstSet(child);
            }
            else
                assert(false, "Unexpected symbol type");
        }
    }

    private void computeDefaults(Grammar grammar)
    {
        import std.algorithm : any;

        auto selection = DefaultAlternativeSelection();

        foreach (nonterminal; grammar.nonterminals)
        {
            if (!requiresDefault(nonterminal))
                continue;

            foreach (priority, alternative; this.parserModel.ruleOf(nonterminal).alternatives)
                if (!alternative.rhs
                    .any!(node => !this.parserModel.properties.isProductive(this.parserModel.symbolOf(node))))
                    selection.addCandidate(nonterminal, alternative, priority, dependenciesOf(alternative));
        }
        this.defaultByNonterminal = selection.selectDefaults;
    }

    private Nonterminal[] dependenciesOf(Alternative alternative)
    {
        Nonterminal[] dependencies = null;

        foreach (node; alternative.rhs)
            if (auto nonterminal = cast(Nonterminal) this.parserModel.symbolOf(node))
                if (requiresDefault(nonterminal))
                    dependencies ~= nonterminal;

        return dependencies;
    }

    private bool requiresDefault(Nonterminal nonterminal)
    {
        return this.parserModel.ruleOf(nonterminal) !is null
            && !this.parserModel.properties.isPredicate(nonterminal)
            && !this.parserModel.properties.isUseless(nonterminal)
            && !this.parserModel.isOption(nonterminal)
            && !this.parserModel.isRepetition(nonterminal);
    }

    /**
     * Tracks candidate alternatives and their dependencies during default selection.
     * Each dependency maps to the candidate indices that wait for its default.
     * A slot is a position in the ready list.
     * It holds the index into candidates of the best ready alternative for one nonterminal.
     * The slot-by-nonterminal map locates that slot so a better candidate can replace its entry
     * and a removal can update the slot of the entry moved from the end of the list.
     */
    private struct DefaultAlternativeSelection
    {
        private Candidate[] candidates;

        private size_t[][Nonterminal] dependents;

        private size_t[] ready;

        private size_t[Nonterminal] slotByNonterminal;

        private Alternative[Nonterminal] defaultByNonterminal;

        Alternative[Nonterminal] selectDefaults()
        {
            while (!this.ready.empty)
            {
                const slot = preferredSlot;
                auto selected = this.candidates[this.ready[slot]];
                const last = this.ready.back;

                this.ready[slot] = last;
                this.slotByNonterminal[this.candidates[last].nonterminal] = slot;
                this.ready.popBack;
                this.slotByNonterminal.remove(selected.nonterminal);
                this.defaultByNonterminal[selected.nonterminal] = selected.alternative;
                foreach_reverse (dependent; this.dependents.get(selected.nonterminal, null))
                    if (--this.candidates[dependent].remainingDependencies == 0)
                        markReady(dependent);
            }
            return this.defaultByNonterminal;
        }

        void addCandidate(Nonterminal nonterminal, Alternative alternative,
            size_t priority, Nonterminal[] dependencies)
        {
            const candidateIndex = this.candidates.length;

            this.candidates ~= Candidate(nonterminal, alternative, priority, dependencies.length);
            foreach (dependency; dependencies)
                this.dependents[dependency] ~= candidateIndex;
            if (dependencies.empty)
                markReady(candidateIndex);
        }

        private void markReady(size_t candidateIndex)
        {
            auto candidate = this.candidates[candidateIndex];

            if (candidate.nonterminal in this.defaultByNonterminal)
                return;
            if (auto slot = candidate.nonterminal in this.slotByNonterminal)
            {
                if (candidate.priority < this.candidates[this.ready[*slot]].priority)
                    this.ready[*slot] = candidateIndex;
            }
            else
            {
                this.slotByNonterminal[candidate.nonterminal] = this.ready.length;
                this.ready ~= candidateIndex;
            }
        }

        private size_t preferredSlot() const
        {
            size_t selectedSlot = 0;
            size_t priority = size_t.max;

            foreach_reverse (slot, candidateIndex; this.ready)
                if (this.candidates[candidateIndex].priority < priority)
                {
                    priority = this.candidates[candidateIndex].priority;
                    selectedSlot = slot;
                }
            return selectedSlot;
        }
    }

    /**
     * Tracks an alternative that can serve as the default for its LHS nonterminal.
     * Its zero-based position in the rule determines its priority, with earlier alternatives preferred.
     * It becomes ready when every RHS reference that requires a default has one.
     */
    private struct Candidate
    {
        Nonterminal nonterminal;

        Alternative alternative;

        size_t priority;

        size_t remainingDependencies;
    }

    public bool isAnonymous(Nonterminal nonterminal) const
    {
        return this.parserModel.isAnonymous(nonterminal);
    }

    public const(BitArray) synchronizationSet(Node node) const
    {
        return this.synchronizationSetByNode.get(node, this.parserModel.emptyTokenSet);
    }

    public const(BitArray) synchronizationSet(Nonterminal nonterminal) const
    {
        return this.synchronizationSetByNonterminal.get(nonterminal, this.parserModel.emptyTokenSet);
    }

    public const(BitArray) expectedSet(Nonterminal nonterminal) const
    {
        return this.expectedSetByNonterminal.get(nonterminal, this.parserModel.emptyTokenSet);
    }

    public const(Alternative) defaultAlternative(Nonterminal nonterminal) const
    {
        return this.defaultByNonterminal.get(nonterminal, null);
    }
}
