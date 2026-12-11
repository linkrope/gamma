module gamma.grammar.hyper.CanonicalGrammar_test;

import gamma.grammar.hyper.CanonicalGrammar : assertEqual;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;

@("starred declarations survive parsing and lowering")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const source = `
        tree* = 'leaf'.
        Start: Word.
        Word*: [ 'a' ].
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        rule("Start: Word");
        rule("Word:");
        rule("Word: a");
        lexical("Word");
    }
    with (fixture)
    {
        parse(source).pass;

        auto meta = parser.buildMetaGrammar;

        assert(meta.nonterminals[0] in meta.starredNonterminals);
        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("canonical comparison ignores rule and alternative order")
unittest
{
    auto actual = TestHyperGrammarBuilder();
    auto expected = TestHyperGrammarBuilder();

    with (actual)
    {
        rule("Start: B A");
        rule("B: b");
        rule("A: a");
        rule("A: z");
    }
    with (expected)
    {
        rule("Start: B A");
        rule("A: z");
        rule("A: a");
        rule("B: b");
    }
    assertEqual(actual.build.hyperGrammar, expected.build.hyperGrammar);
}

@("comparison reports every changed line and preserves duplicates")
unittest
{
    import core.exception : AssertError;
    import std.algorithm : canFind;

    auto actual = TestHyperGrammarBuilder();
    auto expected = TestHyperGrammarBuilder();

    with (actual)
    {
        rule("Start: A b");
        rule("A: a");
        rule("A: a");
        lexical("A");
    }
    with (expected)
    {
        rule("Start: A c");
        rule("A: a");
    }

    auto builtActual = actual.build;
    auto builtExpected = expected.build;
    string message;

    try
        assertEqual(builtActual.hyperGrammar, builtExpected.hyperGrammar);
    catch (AssertError error)
        message = error.msg;
    assert(message.canFind("+lexical A"));
    assert(message.canFind("-Start: A c"));
    assert(message.canFind("+Start: A b"));
    assert(message.canFind("+A: a"));
}

@("comparison retains affix terms and their child order")
unittest
{
    import core.exception : AssertError;
    import std.algorithm : canFind;

    auto actual = TestHyperGrammarBuilder();
    auto expected = TestHyperGrammarBuilder();

    with (actual)
    {
        signature("Start", "<+ Tree>");
        rule("Start <Tree.add(Tree.left, Tree.right)>:");
    }
    with (expected)
    {
        signature("Start", "<+ Tree>");
        rule("Start <Tree.add(Tree.right, Tree.left)>:");
    }

    string message;

    try
        assertEqual(actual.build.hyperGrammar, expected.build.hyperGrammar);
    catch (AssertError error)
        message = error.msg;
    assert(message.canFind("signature Start <+ Tree>"));
    assert(message.canFind("-Start <Tree.add(Tree.right, Tree.left)>:"));
    assert(message.canFind("+Start <Tree.add(Tree.left, Tree.right)>:"));
}

@("compare real nested lowering with an expected hyper grammar")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const source = `
        Tree = 'leaf' | 'branch' Tree Tree.
        Start <+ Tree>: <Tree> ( <+ 'branch' 'leaf' 'leaf': Tree> 'a' ) 'b'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("Start", "<+ Tree>");
        signature("_1", "<+ Tree>");
        rule("Start <Tree>: _1 <Tree> b");
        rule("_1 <Tree.branch(Tree.leaf, Tree.leaf)>: a");
    }
    with (fixture)
    {
        parse(source).pass;
        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}

@("comparison rejects meta alternatives without an identifying terminal")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.algorithm : canFind;
    import std.string : outdent, strip;

    const source = `
        Tree = .
        Start <+ : Tree>: 'a'.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();
    string message;

    with (expected)
    {
        signature("Start", "<+ Tree>");
        rule("Start <Tree.leaf>: a");
    }
    with (fixture)
    {
        parse(source).pass;
        try
            assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
        catch (Exception error)
            message = error.msg;
    }
    assert(message.canFind("unsupported meta alternative"));
}

@("compare real direct option lowering with an expected hyper grammar")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const source = `
        Tree = 'leaf' | 'empty'.
        Start: [ <+ 'leaf': Tree> 'a' ] <+ 'empty': Tree>.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        signature("Start", "<+ Tree>");
        rule("Start <Tree.empty>:");
        rule("Start <Tree.leaf>: a");
    }
    with (fixture)
    {
        parse(source).pass;
        assertEqual(hyperGrammar.plainHyperGrammar, expected.build.hyperGrammar);
    }
}
