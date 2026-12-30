module gamma.parsgen.ell1.OperatorPlausibility_test;

import gamma.grammar.hyper.EBNFConverter : convert;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.parsgen.ell1.ParserAnalysis : analyzeParser;
import log : logger;
import std.algorithm : canFind, filter, startsWith;

@("an enclosing choice can make brackets dead")
unittest
{
    // S: 'a' 'x' | ['a'] 'c'.
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a x");
            rule("S", "_1 c");
            rule("_1", "a");
            option("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    const parserModel = analyzeParser(grammar, grammar.convert).model;

    assert(parserModel.valid);
    // first alternative claims 'a'; second alternative is entered only on 'c',
    // so the operator always skips its body
    assert(logger.entries.filter!"a.level == typeof(a.level).warn"
            .canFind!(entry => entry.message.startsWith("dead brackets")));
}

@("an enclosing choice can make braces dead")
unittest
{
    // S: 'a' 'x' | {'a'} 'c'.
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a x");
            rule("S", "_1 c");
            rule("_1", "a");
            repetition("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    const parserModel = analyzeParser(grammar, grammar.convert).model;

    assert(parserModel.valid);
    // first alternative claims 'a'; second alternative is entered only on 'c',
    // so the operator always skips its body
    assert(logger.entries.filter!"a.level == typeof(a.level).warn"
            .canFind!(entry => entry.message.startsWith("dead braces")));
}

@("unreachable rules are checked for redundant brackets")
unittest
{
    import gamma.grammar.TestGrammarBuilder : symbol;

    // S: 'a'.
    // Unused: [['b']].
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a");
            rule("Unused", "_1");
            rule("_1", "b");
            option("Unused");
            option("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    auto parserModel = analyzeParser(grammar, grammar.convert).model;

    assert(parserModel.valid);
    assert(parserModel.isUseless(grammar.symbol("Unused")));
    // entering the outer brackets establishes 'b' as the lookahead,
    // so the inner brackets always take their body, even in an unreachable rule
    assert(logger.entries.filter!"a.level == typeof(a.level).warn"
            .canFind!(entry => entry.message.startsWith("useless brackets")));
}
