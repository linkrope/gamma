module gamma.grammar.hyper.EBNFConverter_test;

import gamma.grammar.hyper.CanonicalGrammar : assertEqual;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.input.epsilang.fixture : fixture;
import std.string : outdent, strip;

@("convert a direct EBNF group")
unittest
{
    const source = `
        Count = 'Count.zero' | 'Count.inc(' Count ')'.

        S:
            ( <+ 'Count.inc(' 'Count.zero' ')': Count> 'b'
            ).
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("S", "<+ Count>");
        rule("S <Count.inc(Count.zero)>: b");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}

@("convert a nested EBNF group")
unittest
{
    const source = `
        Count = 'Count.zero' | 'Count.inc(' Count ')'.

        S <+ Count>:
            <Count> ( <+ 'Count.inc(' 'Count.zero' ')': Count> 'b'
                )
            'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("S", "<+ Count>");
        signature("_1", "<+ Count>");
        rule("S <Count>: _1 <Count> a");
        rule("_1 <Count.inc(Count.zero)>: b");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}

@("convert a direct EBNF option")
unittest
{
    const source = `
        Count = 'Count.zero' | 'Count.inc(' Count ')'.

        S:
            [ <+ 'Count.inc(' 'Count.zero' ')': Count> 'b'
            ] <+ 'Count.zero': Count>.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("S", "<+ Count>");
        rule("S <Count.inc(Count.zero)>: b");
        rule("S <Count.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}

@("convert a nested EBNF option")
unittest
{
    const source = `
        Count = 'Count.zero' | 'Count.inc(' Count ')'.

        S <+ Count>:
            <Count> [ <+ 'Count.inc(' 'Count.zero' ')': Count> 'b'
                ] <+ 'Count.zero': Count>
            'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("S", "<+ Count>");
        signature("_1", "<+ Count>");
        rule("S <Count>: _1 <Count> a");
        rule("_1 <Count.inc(Count.zero)>: b");
        rule("_1 <Count.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}

@("convert a direct EBNF repetition")
unittest
{
    const source = `
        Count = 'Count.zero' | 'Count.inc(' Count ')'.

        S:
            { <+ 'Count.inc(' Count ')': Count> 'b' <Count>
            } <+ 'Count.zero': Count>.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("S", "<+ Count>");
        rule("S <Count.inc(Count)>: b S <Count>");
        rule("S <Count.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}

@("convert a nested EBNF repetition")
unittest
{
    const source = `
        Count = 'Count.zero' | 'Count.inc(' Count ')'.

        S <+ Count>:
            <Count> { <+ 'Count.inc(' Count ')': Count> 'b' <Count>
                } <+ 'Count.zero': Count>
            'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("S", "<+ Count>");
        signature("_1", "<+ Count>");
        rule("S <Count>: _1 <Count> a");
        rule("_1 <Count.inc(Count)>: b _1 <Count>");
        rule("_1 <Count.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}
