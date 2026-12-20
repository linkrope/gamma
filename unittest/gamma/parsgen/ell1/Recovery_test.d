module gamma.parsgen.ell1.Recovery_test;

import gamma.grammar.TestGrammarBuilder;
import gamma.parsgen.ell1.Analysis;
import gamma.parsgen.ell1.Recovery;

@("recovery defaults break recursive alternative dependencies")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a S");
        rule("S", "b");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto recovery = new Recovery(grammar, analysis);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(recovery.defaultAlternative(grammar.startSymbol) is rule.alternatives[1]);
    assert(recovery.synchronization(rule.alternatives[0].rhs[0]) == [0, 3, 4]);
    assert(recovery.synchronization(rule.alternatives[0].rhs[1]) == [0]);
}

@("recovery synchronization retains tokens beyond mandatory suffixes")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A b c");
        rule("A", "a");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto recovery = new Recovery(grammar, analysis);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(recovery.synchronization(rule.alternatives[0].rhs[0]) == [0, 3, 4]);
    assert(recovery.synchronization(rule.alternatives[0].rhs[1]) == [0, 3, 4]);
    assert(recovery.synchronization(rule.alternatives[0].rhs[2]) == [0, 4]);
}
