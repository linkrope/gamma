module gamma.parsgen.ell1.OperatorPlausibility;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.parsgen.ell1.ParserModel : ParserModel;
import std.bitmanip : BitArray;
import std.range : empty;

/**
 * Checks whether options and repetitions can make a meaningful decision in context.
 * An enclosing decision can force an operator to take or skip its body
 * even when the operator's own entry and exit sets are disjoint.
 * Checks unreachable rules too, since their own decisions can reveal redundancy.
 */
package void checkOperators(ParserModel parserModel, Grammar grammar)
{
    foreach (nonterminal; grammar.nonterminals)
        if (!parserModel.isAnonymous(nonterminal)
            && parserModel.ruleOf(nonterminal) !is null
            && !parserModel.properties.isPredicate(nonterminal))
            parserModel.checkOperatorsIn(nonterminal, parserModel.emptyTokenSet);
}

/**
 * Checks a rule's operator and the operators in its alternatives.
 * A choice supplies each alternative's director set. A single alternative inherits
 * the enclosing lookahead, or FIRST if an operator has just entered its body.
 */
private void checkOperatorsIn(ParserModel parserModel, Nonterminal nonterminal,
    const BitArray lookaheadFromEnclosingDecision)
{
    const firstSet = parserModel.firstSet(nonterminal);
    const followSet = parserModel.followSet(nonterminal);
    const conditional = parserModel.isOption(nonterminal) || parserModel.isRepetition(nonterminal);
    auto alternatives = parserModel.ruleOf(nonterminal).alternatives;

    if (conditional && !lookaheadFromEnclosingDecision.bitsSet.empty)
        parserModel.checkOperatorDecision(nonterminal, lookaheadFromEnclosingDecision, firstSet, followSet);

    const singleAlternativeLookahead = conditional ? firstSet : lookaheadFromEnclosingDecision;

    foreach (alternative; alternatives)
    {
        const lookahead = (alternatives.length > 1)
            ? parserModel.directorSet(alternative) : singleAlternativeLookahead;

        parserModel.checkOperatorsIn(alternative.rhs, lookahead);
    }
}

/**
 * Passes the enclosing lookahead through predicates and into the first
 * anonymous factor. After the first non-predicate factor the lookahead may
 * have changed, so an empty set records that it is unknown.
 */
private void checkOperatorsIn(ParserModel parserModel, Node[] nodes,
    const BitArray lookaheadFromEnclosingDecision)
{
    auto lookahead = lookaheadFromEnclosingDecision.dup;

    foreach (node; nodes)
    {
        auto symbol = parserModel.symbolOf(node);

        if (parserModel.properties.isPredicate(symbol))
            continue;
        if (auto nonterminal = cast(Nonterminal) symbol)
            if (parserModel.isAnonymous(nonterminal))
                parserModel.checkOperatorsIn(nonterminal, lookahead);
        lookahead[] = false;
    }
}

/**
 * Reports an operator whose body always gets skipped, or an option whose
 * body always gets taken. A repetition that must enter can still stop later.
 */
private void checkOperatorDecision(ParserModel parserModel, Nonterminal nonterminal,
    const BitArray lookaheadFromEnclosingDecision, const BitArray firstSet, const BitArray followSet)
{
    import log : warn;

    if ((lookaheadFromEnclosingDecision - followSet).bitsSet.empty
        && (lookaheadFromEnclosingDecision & firstSet).bitsSet.empty)
        warn!"dead %s in %s\n%s"(parserModel.isRepetition(nonterminal) ? "braces" : "brackets",
            nonterminal, parserModel.operatorOf(nonterminal).position);
    else if (parserModel.isOption(nonterminal) && (lookaheadFromEnclosingDecision - firstSet).bitsSet.empty)
        warn!"useless brackets in %s\n%s"(nonterminal, parserModel.operatorOf(nonterminal).position);
}
