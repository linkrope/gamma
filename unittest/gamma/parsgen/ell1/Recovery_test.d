module gamma.parsgen.ell1.Recovery_test;

import gamma.grammar.hyper.TestLoweredGrammarBuilder : TestLoweredGrammarBuilder;
import gamma.parsgen.ell1.Analysis;
import gamma.parsgen.ell1.Recovery;
import std.algorithm : equal;

@("recovery defaults break recursive alternative dependencies")
unittest
{
    TestLoweredGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a S");
        rule("S", "b");
    }
    auto grammar = builder.loweredGrammar;
    auto analysis = new Analysis(grammar);
    auto recovery = new Recovery(grammar, analysis);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(recovery.defaultAlternative(grammar.startSymbol) is rule.alternatives[1]);
    assert(recovery.synchronization(rule.alternatives[0].rhs[0]).bitsSet.equal([0, 3, 4]));
    assert(recovery.synchronization(rule.alternatives[0].rhs[1]).bitsSet.equal([0]));
}

@("recovery synchronization retains tokens beyond mandatory suffixes")
unittest
{
    TestLoweredGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A b c");
        rule("A", "a");
    }
    auto grammar = builder.loweredGrammar;
    auto analysis = new Analysis(grammar);
    auto recovery = new Recovery(grammar, analysis);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(recovery.synchronization(rule.alternatives[0].rhs[0]).bitsSet.equal([0, 3, 4]));
    assert(recovery.synchronization(rule.alternatives[0].rhs[1]).bitsSet.equal([0, 3, 4]));
    assert(recovery.synchronization(rule.alternatives[0].rhs[2]).bitsSet.equal([0, 4]));
}

@("lowered repetition recovery sees continuation and exit without following generated recursion")
unittest
{
    import std.range : empty, front;

    TestLoweredGrammarBuilder builder;

    with (builder)
    {
        rule("S", "_1 f");
        rule("_1", "_2 b _3 e _1");
        rule("_1");
        rule("_2", "a");
        rule("_2");
        rule("_3", "c");
        rule("_3", "d");
        repetition("_1");
        option("_2");
        group("_3");
    }
    auto grammar = builder.loweredGrammar;
    auto analysis = new Analysis(grammar);
    auto recovery = new Recovery(grammar, analysis);
    auto repetition = grammar.rules[1];
    auto body = repetition.alternatives.front;

    assert(analysis.valid);
    assert(recovery.isAnonymous(repetition.lhs.nonterminal));
    assert(recovery.defaultAlternative(repetition.lhs.nonterminal) is null);
    assert(recovery.synchronization(body.rhs[3]).bitsSet.equal([0, 3, 4, 5, 6]));
    assert(recovery.synchronization(body.rhs[4]).bitsSet.empty);
    assert(recovery.expected(repetition.lhs.nonterminal).bitsSet.equal([3, 4, 6]));
    assert(recovery.expected(grammar.rules[2].lhs.nonterminal).bitsSet.equal([4, 6]));
}
