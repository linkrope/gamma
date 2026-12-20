module gamma.parsgen.ell1.OperatorWarnings;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.algorithm : all, any, canFind;
import std.range : empty;

/** Warns when preceding decisions make an option or repetition redundant. */
package void warnOperators(Grammar grammar, Analysis analysis)
{
    foreach (rule; grammar.rules)
        if (analysis.isGenerated(rule.lhs.nonterminal) && !rule.lowering.inlineOperator)
            warnOperatorsIn(grammar, analysis, rule, null);
}

private void warnOperatorsIn(Grammar grammar, Analysis analysis, Rule rule, const int[] possible)
{
    auto nonterminal = rule.lhs.nonterminal;
    const entry = analysis.first(nonterminal);
    const conditional = rule.hasExit;
    auto alternatives = rule.bodyAlternatives;

    if (conditional && !possible.empty)
        warnDecision(rule, possible, entry, analysis.follow(nonterminal));

    const singleAlternativeLookahead = conditional ? entry : possible;

    foreach (alternative; alternatives)
    {
        const lookahead = alternatives.length > 1 ? analysis.director(alternative) : singleAlternativeLookahead;

        warnOperatorsIn(grammar, analysis, rule.bodyRhs(alternative), lookahead);
    }
}

private void warnDecision(Rule rule, const int[] possible, const int[] entry, const int[] exit)
{
    import log : warn;

    if (possible.all!(token => exit.canFind(token)) && !possible.any!(token => entry.canFind(token)))
        warn!"dead %s in %s\n%s"(rule.repeats ? "braces" : "brackets", rule.lhs.nonterminal,
            rule.exitAlternative.position);
    else if (!rule.repeats && possible.all!(token => entry.canFind(token)))
        warn!"useless brackets in %s\n%s"(rule.lhs.nonterminal, rule.exitAlternative.position);
}

private void warnOperatorsIn(Grammar grammar, Analysis analysis, Node[] nodes, const(int)[] possible)
{
    foreach (node; nodes)
    {
        auto symbol = analysis.symbolOf(node);

        if (analysis.isPredicate(symbol))
            continue;
        if (auto nonterminal = cast(Nonterminal) symbol)
        {
            auto rule = grammar.ruleOf(nonterminal);

            if (rule !is null && rule.lowering.inlineOperator)
                warnOperatorsIn(grammar, analysis, rule, possible);
        }
        possible = null;
    }
}
