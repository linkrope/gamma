module gamma.parsgen.ell1.Recovery;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : endToken, separatorToken;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.bitmanip : BitArray;
import std.range : empty;

/** Computes synchronization sets and terminating default alternatives. */
public final class Recovery
{
    private LoweredGrammar grammar;
    private Analysis analysis;
    private BitArray[Node] recoveryByOccurrence;
    private BitArray[Nonterminal] recoveryByNonterminal;
    private BitArray[Nonterminal] expectedByNonterminal;
    private Alternative[Nonterminal] defaultByNonterminal;

    public this(LoweredGrammar grammar, Analysis analysis)
    {
        this.grammar = grammar;
        this.analysis = analysis;
        foreach (nonterminal; grammar.nonterminals)
            if (!isAnonymous(nonterminal) && analysis.isGenerated(nonterminal))
            {
                auto local = analysis.emptyTokenSet;

                local[endToken] = nonterminal == grammar.startSymbol;
                computeSets(nonterminal, local, analysis.emptyTokenSet);
            }
        computeDefaults(grammar);
    }

    public bool isAnonymous(Nonterminal nonterminal) const
    {
        return this.grammar.isAnonymousOperator(nonterminal);
    }

    public BitArray synchronization(Node occurrence) const
    {
        return this.recoveryByOccurrence.get(occurrence, this.analysis.emptyTokenSet).dup;
    }

    public BitArray synchronization(Nonterminal nonterminal) const
    {
        return this.recoveryByNonterminal.get(nonterminal, this.analysis.emptyTokenSet).dup;
    }

    public BitArray expected(Nonterminal nonterminal) const
    {
        return this.expectedByNonterminal.get(nonterminal, this.analysis.emptyTokenSet).dup;
    }

    public const(Alternative) defaultAlternative(Nonterminal nonterminal) const
    {
        return this.defaultByNonterminal.get(nonterminal, null);
    }

    private bool canExit(Nonterminal nonterminal)
    {
        return this.grammar.restoredRule(this.grammar.ruleOf(nonterminal)).hasExit;
    }

    private BitArray computeSets(Nonterminal nonterminal, const BitArray local, const BitArray initialFollow)
    {
        const first = this.analysis.first(nonterminal);
        auto restoredRule = this.grammar.restoredRule(this.grammar.ruleOf(nonterminal));
        const continuation = restoredRule.repeats ? first : this.analysis.emptyTokenSet;

        foreach (alternative; restoredRule.entryAlternatives)
            computeAlternativeSets(nonterminal, restoredRule.bodyNodes(alternative), local, continuation);

        auto synchronization = local | first;

        this.recoveryByNonterminal[nonterminal] = synchronization.dup;
        this.expectedByNonterminal[nonterminal] = restoredRule.hasExit && isAnonymous(nonterminal)
            ? first | initialFollow : first.dup;
        return synchronization;
    }

    private void computeAlternativeSets(Nonterminal nonterminal, Node[] occurrences, const BitArray local,
        const BitArray continuation)
    {
        auto tokens = local | continuation;
        auto following = continuation.dup;

        foreach_reverse (occurrence; occurrences)
        {
            auto symbol = this.analysis.symbolOf(occurrence);
            auto child = cast(Nonterminal) symbol;

            if (this.analysis.isPredicate(symbol))
                continue;

            const first = this.analysis.first(symbol);

            if (cast(Terminal) symbol)
                tokens |= first;
            else if (isAnonymous(child))
            {
                auto childFollow = following.dup;

                if (this.analysis.crossesLexicalBoundary(nonterminal, symbol))
                    childFollow[separatorToken] = true;
                tokens = computeSets(child, tokens, childFollow);
            }
            else if (this.analysis.crossesLexicalBoundary(nonterminal, symbol))
                tokens[separatorToken] = true;
            this.recoveryByOccurrence[occurrence] = tokens.dup;
            tokens |= first;
            if (!this.analysis.isNullable(symbol))
                following[] = false;
            following |= first;
        }
    }

    private struct Candidate
    {
        Nonterminal nonterminal;
        Alternative alternative;
        size_t priority;
        size_t remainingDependencies;
    }

    private struct DefaultCandidates
    {
        Candidate[] candidates;
        size_t[][Nonterminal] dependents;
        size_t[] ready;
        size_t[Nonterminal] slotByNonterminal;
    }

    private void computeDefaults(Grammar grammar)
    {
        DefaultCandidates work = DefaultCandidates();

        foreach (nonterminal; grammar.nonterminals)
            if (requiresDefault(nonterminal))
                registerCandidates(nonterminal, work);
        while (!work.ready.empty)
        {
            const slot = preferredSlot(work.ready, work.candidates);
            auto selected = work.candidates[work.ready[slot]];
            const last = work.ready[$ - 1];

            work.ready[slot] = last;
            work.slotByNonterminal[work.candidates[last].nonterminal] = slot;
            work.ready.length--;
            work.slotByNonterminal.remove(selected.nonterminal);
            this.defaultByNonterminal[selected.nonterminal] = selected.alternative;
            foreach_reverse (dependent; work.dependents.get(selected.nonterminal, null))
                if (--work.candidates[dependent].remainingDependencies == 0)
                    markReady(dependent, work);
        }
    }

    private void registerCandidates(Nonterminal nonterminal, ref DefaultCandidates work)
    {
        foreach (priority, alternative; this.grammar.restoredRule(this.grammar.ruleOf(nonterminal)).entryAlternatives)
        {
            auto dependencies = dependenciesOf(alternative);
            const candidateIndex = work.candidates.length;

            work.candidates ~= Candidate(nonterminal, alternative, priority, dependencies.length);
            foreach (dependency; dependencies)
                work.dependents[dependency] ~= candidateIndex;
            if (dependencies.empty)
                markReady(candidateIndex, work);
        }
    }

    private void markReady(size_t candidateIndex, ref DefaultCandidates work)
    {
        auto candidate = work.candidates[candidateIndex];

        if (candidate.nonterminal in this.defaultByNonterminal)
            return;
        if (auto slot = candidate.nonterminal in work.slotByNonterminal)
        {
            if (candidate.priority < work.candidates[work.ready[*slot]].priority)
                work.ready[*slot] = candidateIndex;
        }
        else
        {
            work.slotByNonterminal[candidate.nonterminal] = work.ready.length;
            work.ready ~= candidateIndex;
        }
    }

    private size_t preferredSlot(const size_t[] ready, const Candidate[] candidates)
    {
        size_t selectedSlot = 0;
        size_t priority = size_t.max;

        foreach_reverse (slot, candidateIndex; ready)
            if (candidates[candidateIndex].priority < priority)
            {
                priority = candidates[candidateIndex].priority;
                selectedSlot = slot;
            }
        return selectedSlot;
    }

    private Nonterminal[] dependenciesOf(Alternative alternative)
    {
        Nonterminal[] dependencies = null;

        foreach (occurrence; alternative.rhs)
            if (auto nonterminal = cast(Nonterminal) this.analysis.symbolOf(occurrence))
                if (requiresDefault(nonterminal))
                    dependencies ~= nonterminal;
        return dependencies;
    }

    private bool requiresDefault(Nonterminal nonterminal)
    {
        return this.analysis.isGenerated(nonterminal)
            && !canExit(nonterminal);
    }

}
