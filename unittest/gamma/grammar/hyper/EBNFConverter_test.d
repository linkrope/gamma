module gamma.grammar.hyper.EBNFConverter_test;

import gamma.grammar.hyper.GrammarDiff : diff;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.input.epsilang.fixture : fixture;
import std.range : empty;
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

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            nonterminal("_1");
            signature("S", "<+ Count>");
            rule("S <Count.inc(Count.zero)>", "b");
            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(difference.empty, '\n' ~ difference);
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

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("S", "<+ Count>");
            signature("_1", "<+ Count>");
            rule("S <Count>", "_1 <Count> a");
            rule("_1 <Count.inc(Count.zero)>", "b");
            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(difference.empty, '\n' ~ difference);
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

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            nonterminal("_1");
            signature("S", "<+ Count>");
            rule("S <Count.inc(Count.zero)>", "b");
            rule("S <Count.zero>");
            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(difference.empty, '\n' ~ difference);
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

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("S", "<+ Count>");
            signature("_1", "<+ Count>");
            rule("S <Count>", "_1 <Count> a");
            rule("_1 <Count.inc(Count.zero)>", "b");
            rule("_1 <Count.zero>");
            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(difference.empty, '\n' ~ difference);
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

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            nonterminal("_1");
            signature("S", "<+ Count>");
            rule("S <Count.inc(Count)>", "b S <Count>");
            rule("S <Count.zero>");
            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(difference.empty, '\n' ~ difference);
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

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("S", "<+ Count>");
            signature("_1", "<+ Count>");
            rule("S <Count>", "_1 <Count> a");
            rule("_1 <Count.inc(Count)>", "b _1 <Count>");
            rule("_1 <Count.zero>");
            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(difference.empty, '\n' ~ difference);
    }
}

@("starred declarations survive parsing and lowering")
unittest
{
    import std.range : front;

    const source = `
        tree* = 'leaf'.
        Start: Word.
        Word*: [ 'a' ].
        `.outdent.strip;

    auto expected()
    {
        with (TestHyperGrammarBuilder())
        {
            nonterminal("_2");
            rule("Start", "Word");
            rule("Word");
            rule("Word", "a");
            starred("Word");

            return hyperGrammar;
        }
    }

    with (fixture)
    {
        parse(source).pass;

        auto meta = parser.buildMetaGrammar;

        const difference = diff(hyperGrammar.plainHyperGrammar, expected);

        assert(meta.nonterminals.front in meta.starredNonterminals);
        assert(difference.empty, '\n' ~ difference);
    }
}
