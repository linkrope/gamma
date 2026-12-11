module gamma.grammar.hyper.EBNFConverter_test;

import gamma.grammar.hyper.CanonicalGrammar : assertEqual;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.input.epsilang.fixture : fixture;
import std.string : outdent, strip;

@("convert a direct EBNF group")
unittest
{
    const source = `
        Tree = 'Tree.zero' | 'Tree.one(' Tree ')'.

        S:
            ( <+ 'Tree.one(' 'Tree.zero' ')': Tree> 'b'
            ).
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("S", "<+ Tree>");
        rule("S <Tree.one(Tree.zero)>: b");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("convert a nested EBNF group")
unittest
{
    const source = `
        Tree = 'Tree.zero' | 'Tree.one(' Tree ')'.

        S <+ Tree>:
            <Tree> ( <+ 'Tree.one(' 'Tree.zero' ')': Tree> 'b'
                )
            'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("S", "<+ Tree>");
        signature("_1", "<+ Tree>");
        rule("S <Tree>: _1 <Tree> a");
        rule("_1 <Tree.one(Tree.zero)>: b");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("convert a direct EBNF option")
unittest
{
    const source = `
        Tree = 'Tree.zero' | 'Tree.one(' Tree ')'.

        S:
            [ <+ 'Tree.one(' 'Tree.zero' ')': Tree> 'b'
            ] <+ 'Tree.zero': Tree>.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("S", "<+ Tree>");
        rule("S <Tree.one(Tree.zero)>: b");
        rule("S <Tree.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("convert a nested EBNF option")
unittest
{
    const source = `
        Tree = 'Tree.zero' | 'Tree.one(' Tree ')'.

        S <+ Tree>:
            <Tree> [ <+ 'Tree.one(' 'Tree.zero' ')': Tree> 'b'
                ] <+ 'Tree.zero': Tree>
            'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("S", "<+ Tree>");
        signature("_1", "<+ Tree>");
        rule("S <Tree>: _1 <Tree> a");
        rule("_1 <Tree.one(Tree.zero)>: b");
        rule("_1 <Tree.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("convert a direct EBNF repetition")
unittest
{
    const source = `
        Tree = 'Tree.zero' | 'Tree.one(' Tree ')'.

        S:
            { <+ 'Tree.one(' Tree ')': Tree> 'b' <Tree>
            } <+ 'Tree.zero': Tree>.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("S", "<+ Tree>");
        rule("S <Tree.one(Tree)>: b S <Tree>");
        rule("S <Tree.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("convert a nested EBNF repetition")
unittest
{
    const source = `
        Tree = 'Tree.zero' | 'Tree.one(' Tree ')'.

        S <+ Tree>:
            <Tree> { <+ 'Tree.one(' Tree ')': Tree> 'b' <Tree>
                } <+ 'Tree.zero': Tree>
            'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("S", "<+ Tree>");
        signature("_1", "<+ Tree>");
        rule("S <Tree>: _1 <Tree> a");
        rule("_1 <Tree.one(Tree)>: b _1 <Tree>");
        rule("_1 <Tree.zero>:");
    }

    with (fixture)
    {
        parse(source).pass;

        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}
