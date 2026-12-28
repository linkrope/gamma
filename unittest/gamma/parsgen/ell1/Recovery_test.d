module gamma.parsgen.ell1.Recovery_test;

import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.parsgen.ell1.ParserModel;
import gamma.parsgen.ell1.Recovery;
import std.algorithm : equal;

@("recovery defaults break recursive alternative dependencies")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a S");
            rule("S", "b");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);
    auto recovery = new Recovery(grammar, parserModel);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(recovery.defaultAlternative(grammar.startSymbol) is rule.alternatives[1]);
    assert(recovery.synchronization(rule.alternatives[0].rhs[0]).bitsSet.equal([0, 3, 4]));
    assert(recovery.synchronization(rule.alternatives[0].rhs[1]).bitsSet.equal([0]));
}

@("recovery synchronization retains tokens beyond mandatory suffixes")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A b c");
            rule("A", "a");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);
    auto recovery = new Recovery(grammar, parserModel);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(recovery.synchronization(rule.alternatives[0].rhs[0]).bitsSet.equal([0, 3, 4]));
    assert(recovery.synchronization(rule.alternatives[0].rhs[1]).bitsSet.equal([0, 3, 4]));
    assert(recovery.synchronization(rule.alternatives[0].rhs[2]).bitsSet.equal([0, 4]));
}

@("repetition recovery sees continuation and exit")
unittest
{
    import gamma.grammar.hyper.EBNFConverter : convert;
    import std.range : front;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "_1 f");
            rule("_1", "_2 b _3 e");
            rule("_2", "a");
            rule("_3", "c");
            rule("_3", "d");
            repetition("_1");
            option("_2");
            group("_3");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto recovery = new Recovery(grammar, parserModel);
    auto repetition = parserModel.ruleOf(grammar.nonterminals[1]);
    auto body = repetition.alternatives.front;

    assert(parserModel.valid);
    assert(recovery.isAnonymous(repetition.lhs.nonterminal));
    assert(recovery.defaultAlternative(repetition.lhs.nonterminal) is null);
    assert(recovery.synchronization(body.rhs[3]).bitsSet.equal([0, 3, 4, 5, 6]));
    assert(recovery.expected(repetition.lhs.nonterminal).bitsSet.equal([3, 4, 6]));
    assert(recovery.expected(grammar.nonterminals[2]).bitsSet.equal([4, 6]));
}

@("anonymous option excludes inherited FOLLOW from expected tokens")
unittest
{
    import gamma.grammar.hyper.EBNFConverter : convert;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A x");
            rule("A", "_1");
            rule("_1", "a");
            rule("A", "b");
            option("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto recovery = new Recovery(grammar, parserModel);
    auto anonymousOption = grammar.nonterminals[2];

    assert(parserModel.valid);
    assert(parserModel.isAnonymous(anonymousOption));
    assert(parserModel.followSet(anonymousOption).bitsSet.equal([3]));
    assert(recovery.expected(anonymousOption).bitsSet.equal([4]));
}
