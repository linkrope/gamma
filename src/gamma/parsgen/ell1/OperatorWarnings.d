module gamma.parsgen.ell1.OperatorWarnings;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.parsgen.ell1.ParserModel : ParserModel;
import std.bitmanip : BitArray;
import std.range : empty;

/** Warns when preceding decisions make an option or repetition redundant. */
package void warnOperators(Grammar grammar, ParserModel parserModel)
{
    foreach (nonterminal; grammar.nonterminals)
        if (parserModel.isGenerated(nonterminal) && !parserModel.isAnonymous(nonterminal))
            warnOperatorsIn(parserModel, nonterminal, parserModel.emptyTokenSet);
}

private void warnOperatorsIn(ParserModel parserModel, Nonterminal nonterminal, const BitArray possible)
{
    const firstSet = parserModel.firstSet(nonterminal);
    const conditional = parserModel.hasExit(nonterminal);
    auto alternatives = parserModel.ruleOf(nonterminal).alternatives;

    if (conditional && !possible.bitsSet.empty)
        warnDecision(parserModel, nonterminal, possible, firstSet, parserModel.followSet(nonterminal));

    const singleAlternativeLookahead = conditional ? firstSet : possible;

    foreach (alternative; alternatives)
    {
        const lookahead = alternatives.length > 1
            ? parserModel.directorSet(alternative) : singleAlternativeLookahead;

        warnOperatorsIn(parserModel, alternative.rhs, lookahead);
    }
}

private void warnDecision(ParserModel parserModel, Nonterminal nonterminal, const BitArray possible,
    const BitArray firstSet, const BitArray followSet)
{
    import log : warn;

    if ((possible - followSet).bitsSet.empty && (possible & firstSet).bitsSet.empty)
        warn!"dead %s in %s\n%s"(parserModel.repeats(nonterminal) ? "braces" : "brackets", nonterminal,
            parserModel.operatorOf(nonterminal).position);
    else if (!parserModel.repeats(nonterminal) && (possible - firstSet).bitsSet.empty)
        warn!"useless brackets in %s\n%s"(nonterminal, parserModel.operatorOf(nonterminal).position);
}

private void warnOperatorsIn(ParserModel parserModel, Node[] nodes, const BitArray possible)
{
    auto lookahead = possible.dup;

    foreach (node; nodes)
    {
        auto symbol = parserModel.symbolOf(node);

        if (parserModel.isPredicate(symbol))
            continue;
        if (auto nonterminal = cast(Nonterminal) symbol)
            if (parserModel.isAnonymous(nonterminal))
                warnOperatorsIn(parserModel, nonterminal, lookahead);
        lookahead[] = false;
    }
}
