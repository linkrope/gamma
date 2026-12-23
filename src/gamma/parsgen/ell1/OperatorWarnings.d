module gamma.parsgen.ell1.OperatorWarnings;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.bitmanip : BitArray;
import std.range : empty;

/** Warns when preceding decisions make an option or repetition redundant. */
package void warnOperators(Grammar grammar, Analysis analysis)
{
    foreach (nonterminal; grammar.nonterminals)
        if (analysis.isGenerated(nonterminal) && !analysis.isAnonymous(nonterminal))
            warnOperatorsIn(analysis, nonterminal, analysis.emptyTokenSet);
}

private void warnOperatorsIn(Analysis analysis, Nonterminal nonterminal, const BitArray possible)
{
    const entry = analysis.first(nonterminal);
    const conditional = analysis.hasExit(nonterminal);
    auto alternatives = analysis.ruleOf(nonterminal).alternatives;

    if (conditional && !possible.bitsSet.empty)
        warnDecision(analysis, nonterminal, possible, entry, analysis.follow(nonterminal));

    const singleAlternativeLookahead = conditional ? entry : possible;

    foreach (alternative; alternatives)
    {
        const lookahead = alternatives.length > 1 ? analysis.director(alternative) : singleAlternativeLookahead;

        warnOperatorsIn(analysis, alternative.rhs, lookahead);
    }
}

private void warnDecision(Analysis analysis, Nonterminal nonterminal, const BitArray possible, const BitArray entry,
    const BitArray exit)
{
    import log : warn;

    if ((possible - exit).bitsSet.empty && (possible & entry).bitsSet.empty)
        warn!"dead %s in %s\n%s"(analysis.repeats(nonterminal) ? "braces" : "brackets", nonterminal,
            analysis.operatorOf(nonterminal).position);
    else if (!analysis.repeats(nonterminal) && (possible - entry).bitsSet.empty)
        warn!"useless brackets in %s\n%s"(nonterminal, analysis.operatorOf(nonterminal).position);
}

private void warnOperatorsIn(Analysis analysis, Node[] nodes, const BitArray possible)
{
    auto lookahead = possible.dup;

    foreach (node; nodes)
    {
        auto symbol = analysis.symbolOf(node);

        if (analysis.isPredicate(symbol))
            continue;
        if (auto nonterminal = cast(Nonterminal) symbol)
            if (analysis.isAnonymous(nonterminal))
                warnOperatorsIn(analysis, nonterminal, lookahead);
        lookahead[] = false;
    }
}
