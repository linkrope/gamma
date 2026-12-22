module gamma.parsgen.ell1.OperatorWarnings;

import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar, RuleBody;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.algorithm : all, any, canFind;
import std.range : empty;

/** Warns when preceding decisions make an option or repetition redundant. */
package void warnOperators(LoweredGrammar grammar, Analysis analysis)
{
    foreach (rule; grammar.rules)
        if (analysis.isGenerated(rule.lhs.nonterminal) && !grammar.isInlineOperator(rule.lhs.nonterminal))
            warnOperatorsIn(grammar, analysis, rule, null);
}

private void warnOperatorsIn(LoweredGrammar grammar, Analysis analysis, Rule rule, const int[] possible)
{
    auto nonterminal = rule.lhs.nonterminal;
    auto body = grammar.body(rule);
    const entry = analysis.first(nonterminal);
    const conditional = body.hasExit;
    auto alternatives = body.alternatives;

    if (conditional && !possible.empty)
        warnDecision(rule, body, possible, entry, analysis.follow(nonterminal));

    const singleAlternativeLookahead = conditional ? entry : possible;

    foreach (alternative; alternatives)
    {
        const lookahead = alternatives.length > 1 ? analysis.director(alternative) : singleAlternativeLookahead;

        warnOperatorsIn(grammar, analysis, body.rhs(alternative), lookahead);
    }
}

private void warnDecision(Rule rule, RuleBody body, const int[] possible, const int[] entry, const int[] exit)
{
    import log : warn;

    if (possible.all!(token => exit.canFind(token)) && !possible.any!(token => entry.canFind(token)))
        warn!"dead %s in %s\n%s"(body.repeats ? "braces" : "brackets", rule.lhs.nonterminal,
            body.exitAlternative.position);
    else if (!body.repeats && possible.all!(token => entry.canFind(token)))
        warn!"useless brackets in %s\n%s"(rule.lhs.nonterminal, body.exitAlternative.position);
}

private void warnOperatorsIn(LoweredGrammar grammar, Analysis analysis, Node[] nodes, const(int)[] possible)
{
    foreach (node; nodes)
    {
        auto symbol = analysis.symbolOf(node);

        if (analysis.isPredicate(symbol))
            continue;
        if (auto nonterminal = cast(Nonterminal) symbol)
        {
            auto rule = grammar.ruleOf(nonterminal);

            if (rule !is null && grammar.isInlineOperator(nonterminal))
                warnOperatorsIn(grammar, analysis, rule, possible);
        }
        possible = null;
    }
}
