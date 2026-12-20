module gamma.parsgen.ell1.Recovery;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;
import gamma.grammar.hyper.Option : Option;
import gamma.grammar.hyper.Repetition : Repetition;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.algorithm : canFind;

/** Computes synchronization sets and terminating default alternatives. */
public final class Recovery
{
    private Analysis analysis;
    private int[][Node] recoveryByOccurrence;
    private int[][Nonterminal] recoveryByNonterminal;
    private int[][Nonterminal] expectedByNonterminal;
    private Alternative[Nonterminal] defaultByNonterminal;

    public this(Grammar grammar, Analysis analysis)
    {
        this.analysis = analysis;
        foreach (nonterminal; grammar.nonterminals)
            if (!isAnonymous(nonterminal) && analysis.body(nonterminal) !is null && !analysis.isPredicate(nonterminal))
                computeSets(nonterminal, nonterminal == grammar.startSymbol ? [0] : null, null);
        computeDefaults(grammar);
    }

    public bool isAnonymous(Nonterminal nonterminal) const
    {
        return cast(AnonymousNonterminal) nonterminal !is null;
    }

    public int[] synchronization(Node occurrence)
    {
        return this.recoveryByOccurrence.get(occurrence, null).dup;
    }

    public int[] synchronization(Nonterminal nonterminal)
    {
        return this.recoveryByNonterminal.get(nonterminal, null).dup;
    }

    public int[] expected(Nonterminal nonterminal)
    {
        return this.expectedByNonterminal.get(nonterminal, null).dup;
    }

    public Alternative defaultAlternative(Nonterminal nonterminal)
    {
        return this.defaultByNonterminal.get(nonterminal, null);
    }

    private bool canExit(Nonterminal nonterminal)
    {
        auto operator = this.analysis.operatorOf(nonterminal);

        return cast(Option) operator !is null || cast(Repetition) operator !is null;
    }

    private int[] computeSets(Nonterminal nonterminal, int[] local, int[] initialFollow)
    {
        const first = this.analysis.first(nonterminal);
        const repetition = cast(Repetition) this.analysis.operatorOf(nonterminal) !is null;

        foreach (alternative; this.analysis.body(nonterminal).alternatives)
            computeAlternativeSets(nonterminal, alternative, local, repetition ? first : null);
        this.recoveryByNonterminal[nonterminal] = unionTokens(local, first);
        this.expectedByNonterminal[nonterminal] = canExit(nonterminal) && isAnonymous(nonterminal)
            ? unionTokens(first, initialFollow) : first.dup;
        return this.recoveryByNonterminal[nonterminal];
    }

    private void computeAlternativeSets(Nonterminal nonterminal, Alternative alternative, const int[] local,
        const int[] continuation)
    {
        auto tokens = unionTokens(local, continuation);
        auto following = continuation.dup;

        foreach_reverse (occurrence; alternative.rhs)
        {
            auto symbol = this.analysis.symbolOf(occurrence);
            auto child = cast(Nonterminal) symbol;

            if (this.analysis.isPredicate(symbol))
                continue;
            if (cast(Terminal) symbol)
                tokens = unionTokens(tokens, this.analysis.first(symbol));
            else if (isAnonymous(child))
                tokens = computeSets(child, tokens, this.analysis.crossesLexicalBoundary(nonterminal, symbol)
                        ? unionTokens(following, [2]) : following);
            else if (this.analysis.crossesLexicalBoundary(nonterminal, symbol))
                tokens = unionTokens(tokens, [2]);
            this.recoveryByOccurrence[occurrence] = tokens;
            tokens = unionTokens(tokens, this.analysis.first(symbol));
            if (!this.analysis.isNullable(symbol))
                following = null;
            following = unionTokens(following, this.analysis.first(symbol));
        }
    }

    private struct Candidate
    {
        Nonterminal nonterminal;
        Alternative alternative;
        size_t priority;
        size_t remainingDependencies;
    }

    private void computeDefaults(Grammar grammar)
    {
        Candidate[] candidates;
        size_t[][Nonterminal] dependents;
        size_t[] ready;
        size_t[Nonterminal] slotByNonterminal;

        foreach (nonterminal; grammar.nonterminals)
            if (requiresDefault(nonterminal))
                registerCandidates(nonterminal, candidates, dependents, ready, slotByNonterminal);
        while (ready.length != 0)
        {
            const slot = preferredSlot(ready, candidates);
            auto selected = candidates[ready[slot]];
            const last = ready[$ - 1];

            ready[slot] = last;
            slotByNonterminal[candidates[last].nonterminal] = slot;
            ready.length--;
            slotByNonterminal.remove(selected.nonterminal);
            this.defaultByNonterminal[selected.nonterminal] = selected.alternative;
            foreach_reverse (dependent; dependents.get(selected.nonterminal, null))
                if (--candidates[dependent].remainingDependencies == 0)
                    markReady(dependent, candidates, ready, slotByNonterminal);
        }
    }

    private void registerCandidates(Nonterminal nonterminal, ref Candidate[] candidates,
        ref size_t[][Nonterminal] dependents, ref size_t[] ready, ref size_t[Nonterminal] slotByNonterminal)
    {
        foreach (priority, alternative; this.analysis.body(nonterminal).alternatives)
        {
            auto dependencies = dependenciesOf(alternative);
            const candidateIndex = candidates.length;

            candidates ~= Candidate(nonterminal, alternative, priority, dependencies.length);
            foreach (dependency; dependencies)
                dependents[dependency] ~= candidateIndex;
            if (dependencies.length == 0)
                markReady(candidateIndex, candidates, ready, slotByNonterminal);
        }
    }

    private void markReady(size_t candidateIndex, Candidate[] candidates, ref size_t[] ready,
        ref size_t[Nonterminal] slotByNonterminal)
    {
        auto candidate = candidates[candidateIndex];

        if (candidate.nonterminal in this.defaultByNonterminal)
            return;
        if (auto slot = candidate.nonterminal in slotByNonterminal)
        {
            if (candidate.priority < candidates[ready[*slot]].priority)
                ready[*slot] = candidateIndex;
        }
        else
        {
            slotByNonterminal[candidate.nonterminal] = ready.length;
            ready ~= candidateIndex;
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
        Nonterminal[] dependencies;

        foreach (occurrence; alternative.rhs)
            if (auto nonterminal = cast(Nonterminal) this.analysis.symbolOf(occurrence))
                if (requiresDefault(nonterminal))
                    dependencies ~= nonterminal;
        return dependencies;
    }

    private bool requiresDefault(Nonterminal nonterminal)
    {
        return this.analysis.body(nonterminal) !is null && !this.analysis.isPredicate(nonterminal)
            && !canExit(nonterminal);
    }

}

private int[] unionTokens(const int[] lhs, const int[] rhs)
{
    import std.algorithm : sort;

    auto tokens = lhs.dup;

    foreach (token; rhs)
        if (!tokens.canFind(token))
            tokens ~= token;
    tokens.sort;
    return tokens;
}
