module gamma.parsgen.ell1.Recovery_test;

import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.lexgen.Token : endToken;
import gamma.parsgen.ell1.ParserModel : ParserModel;
import gamma.parsgen.ell1.Recovery;
import gamma.parsgen.ell1.TestTokens : terminalForToken;
import std.algorithm : equal;

@("recovery defaults break recursive alternative dependencies")
unittest
{
    // S: 'a' S | 'b'.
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
    auto recovery = new Recovery(new ParserModel(grammar, grammar));
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(recovery.defaultAlternative(grammar.startSymbol) is rule.alternatives[1]);
    assert(recovery.synchronizationSet(rule.alternatives[0].rhs[0]).bitsSet.equal([endToken, 3, 4]));
    assert(recovery.synchronizationSet(rule.alternatives[0].rhs[1]).bitsSet.equal([endToken]));
}

@("recovery default ties prefer the last ready nonterminal")
unittest
{
    // S: A.
    // A: 'a' B | 'x'.
    // B: 'b' A | 'y'.
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A");
            rule("A", "a B");
            rule("A", "x");
            rule("B", "b A");
            rule("B", "y");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto recovery = new Recovery(new ParserModel(grammar, grammar));

    with (grammar.ruleOf(grammar.nonterminals[1]))
    {
        assert(recovery.defaultAlternative(lhs.nonterminal) is alternatives[0]);
    }
    with (grammar.ruleOf(grammar.nonterminals[2]))
    {
        assert(recovery.defaultAlternative(lhs.nonterminal) is alternatives[1]);
    }
}

@("recovery synchronization retains tokens beyond mandatory suffixes")
unittest
{
    // S: A 'b' 'c'.
    // A: 'a'.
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
    auto recovery = new Recovery(new ParserModel(grammar, grammar));
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(grammar.terminalForToken(3).toString == "'b'");
    assert(grammar.terminalForToken(4).toString == "'c'");
    assert(recovery.synchronizationSet(rule.alternatives[0].rhs[0]).bitsSet.equal([endToken, 3, 4]));
    assert(recovery.synchronizationSet(rule.alternatives[0].rhs[1]).bitsSet.equal([endToken, 3, 4]));
    assert(recovery.synchronizationSet(rule.alternatives[0].rhs[2]).bitsSet.equal([endToken, 4]));
}

@("repetition recovery sees continuation and exit")
unittest
{
    import gamma.grammar.hyper.EBNFConverter : convert;
    import std.range : front;

    // S: {['a'] 'b' ('c' | 'd') 'e'} 'f'.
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
    auto recovery = new Recovery(parserModel);
    auto repetition = parserModel.ruleOf(grammar.nonterminals[1]);
    auto body = repetition.alternatives.front;

    assert(grammar.terminalForToken(3).toString == "'f'");
    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(grammar.terminalForToken(5).toString == "'e'");
    assert(grammar.terminalForToken(6).toString == "'a'");
    assert(parserModel.valid);
    assert(recovery.isAnonymous(repetition.lhs.nonterminal));
    assert(recovery.defaultAlternative(repetition.lhs.nonterminal) is null);
    assert(recovery.synchronizationSet(body.rhs[3]).bitsSet.equal([endToken, 3, 4, 5, 6]));
    assert(recovery.expectedSet(repetition.lhs.nonterminal).bitsSet.equal([3, 4, 6]));
    assert(recovery.expectedSet(grammar.nonterminals[2]).bitsSet.equal([4, 6]));
}

@("anonymous option excludes inherited FOLLOW from expected tokens")
unittest
{
    import gamma.grammar.hyper.EBNFConverter : convert;

    // S: A 'x'.
    // A: ['a'] | 'b'.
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
    auto recovery = new Recovery(parserModel);
    auto option = grammar.nonterminals[2];

    assert(grammar.terminalForToken(3).toString == "'x'");
    assert(grammar.terminalForToken(4).toString == "'a'");
    assert(parserModel.valid);
    assert(parserModel.isAnonymous(option));
    assert(parserModel.followSet(option).bitsSet.equal([3]));
    assert(recovery.expectedSet(option).bitsSet.equal([4]));
}
