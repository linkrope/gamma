module gamma.parsgen.ell1.OperatorWarnings;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.Operator : Operator;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.algorithm : all, any, canFind;
import std.range : empty;

/** Warns when preceding decisions make an option or repetition redundant. */
package void warnOperators(Grammar grammar, Analysis analysis)
{
    import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;

    foreach (nonterminal; grammar.nonterminals)
        if (analysis.isGenerated(nonterminal) && !cast(AnonymousNonterminal) nonterminal)
            warnOperatorsIn(analysis, nonterminal, null);
}

private void warnOperatorsIn(Analysis analysis, Nonterminal nonterminal, const int[] possible)
{
    auto operator = analysis.operatorOf(nonterminal);
    const entry = analysis.first(nonterminal);
    const conditional = operator !is null && operator.hasExit;
    auto rule = analysis.body(nonterminal);

    if (conditional && !possible.empty)
        warnDecision(operator, nonterminal, possible, entry, analysis.follow(nonterminal));
    const singleAlternativeLookahead = conditional ? entry : possible;

    foreach (alternative; rule.alternatives)
    {
        const lookahead = rule.alternatives.length > 1 ? analysis.director(alternative) : singleAlternativeLookahead;

        warnOperatorsIn(analysis, alternative, lookahead);
    }
}

private void warnDecision(Operator operator, Nonterminal nonterminal, const int[] possible,
    const int[] entry, const int[] exit)
{
    import log : warn;

    if (possible.all!(token => exit.canFind(token)) && !possible.any!(token => entry.canFind(token)))
        warn!"dead %s in %s\n%s"(operator.repeats ? "braces" : "brackets", nonterminal, operator.position);
    else if (!operator.repeats && possible.all!(token => entry.canFind(token)))
        warn!"useless brackets in %s\n%s"(nonterminal, operator.position);
}

private void warnOperatorsIn(Analysis analysis, Alternative alternative, const(int)[] possible)
{
    foreach (node; alternative.rhs)
    {
        auto symbol = analysis.symbolOf(node);

        if (analysis.isPredicate(symbol))
            continue;
        if (cast(Operator) node)
        {
            auto nonterminal = cast(Nonterminal) symbol;

            assert(nonterminal !is null);
            warnOperatorsIn(analysis, nonterminal, possible);
        }
        possible = null;
    }
}
