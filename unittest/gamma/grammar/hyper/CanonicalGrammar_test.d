module gamma.grammar.hyper.CanonicalGrammar_test;

import gamma.grammar.hyper.CanonicalGrammar : assertEqual;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;

@("compare plain grammars including rule-less nonterminals")
unittest
{
    import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;
    import gamma.grammar.hyper.CanonicalGrammar : canonical;
    import std.string : outdent, strip;

    auto builder = TestGrammarBuilder();

    with (builder)
    {
        rule("Start: Missing");
        nonterminal("Unused");
    }

    const expected = `
        nonterminal Missing
        nonterminal Unused
        Start: Missing
        `.outdent.strip;

    assert(canonical(builder.grammar) == expected);
}

@("compare plain and hyper views of test grammars")
unittest
{
    import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;

    auto plain = TestGrammarBuilder();
    auto hyper = TestHyperGrammarBuilder();

    with (plain)
    {
        rule("Start: Missing");
        nonterminal("Unused");
    }
    with (hyper)
    {
        rule("Start: Missing");
        nonterminal("Unused");
    }
    assertEqual(hyper.grammar, plain.grammar);
}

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
        nonterminal("_2");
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
        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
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
    assertEqual(actual.hyperGrammar, expected.hyperGrammar);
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

    auto actualHyperGrammar = actual.hyperGrammar;
    auto expectedHyperGrammar = expected.hyperGrammar;
    string message;

    try
        assertEqual(actualHyperGrammar, expectedHyperGrammar);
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
        assertEqual(actual.hyperGrammar, expected.hyperGrammar);
    catch (AssertError error)
        message = error.msg;
    assert(message.canFind("signature Start <+ Tree>"));
    assert(message.canFind(`-Start <"Tree.add(Tree.right, Tree.left)">:`));
    assert(message.canFind(`+Start <"Tree.add(Tree.left, Tree.right)">:`));
}

@("compare real nested lowering with an expected hyper grammar")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const source = `
        Tree = 'Tree.leaf' | 'Tree.branch(' Tree ', ' Tree ')'.
        Start <+ Tree>: <Tree> ( <+ 'Tree.branch(' 'Tree.leaf' ', ' 'Tree.leaf' ')': Tree> 'a' ) 'b'.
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
        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}

@("compare the plain grammar view of real lowering")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const source = `
        Tree = 'Tree.leaf'.
        Start: [ 'a' ].
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        rule("Start:");
        rule("Start: a");
    }
    with (fixture)
    {
        parse(source).pass;
        assertEqual(hyperGrammar.plainHyperGrammar.grammar, expected.grammar);
    }
}

@("different meta alternatives with the same affix form compare equal")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const first = `
        Tree = 'a' 'b'.
        Start <+ 'a' 'b': Tree>: 'a'.
        `.outdent.strip;
    const second = `
        Tree = 'ab'.
        Start <+ 'ab': Tree>: 'a'.
        `.outdent.strip;
    auto firstFixture = fixture;
    auto secondFixture = fixture;

    firstFixture.parse(first).pass;
    secondFixture.parse(second).pass;
    assertEqual(firstFixture.hyperGrammar, secondFixture.hyperGrammar);
}

@("canonical output renders empty and punctuated affix forms")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import gamma.grammar.hyper.CanonicalGrammar : canonical;
    import std.string : outdent, strip;

    const source = `
        Tree = 'prefix,' Tree '"' | .
        Start <+ 'prefix,' '"': Tree>: 'a'.
        `.outdent.strip;
    const expected = `
        signature Start <+ Tree>
        Start <"prefix,\"">: a
        `.outdent.strip;

    with (fixture)
    {
        parse(source).pass;
        assert(canonical(hyperGrammar.plainHyperGrammar) == expected);
    }
}

@("canonical output quotes each affix form and decodes escapes")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import gamma.grammar.hyper.CanonicalGrammar : canonical;
    import std.string : join, outdent, strip;

    const source = `
        Tree = 'a,b' | 'line\n"quote"' | .
        Start <+ 'a,b': Tree, + 'line\n"quote"': Tree, + : Tree>: 'a'.
        `.outdent.strip;
    const expected = `
        signature Start <+ Tree, + Tree, + Tree>
        Start <"a,b", "line\n\"quote\"", "">: a
        `.outdent.strip;

    with (fixture)
    {
        parse(source);
        assert(parser.getErrorCount == 0, diagnostics.join("\n"));
        assert(canonical(hyperGrammar.plainHyperGrammar) == expected);
    }
}

@("canonical output decodes hexadecimal terminal escapes")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import gamma.grammar.hyper.CanonicalGrammar : canonical;
    import std.string : outdent, strip;

    const source = `
        Tree = '\x41\u0042'.
        Start <+ '\x41\u0042': Tree>: 'a'.
        `.outdent.strip;
    const expected = `
        signature Start <+ Tree>
        Start <"AB">: a
        `.outdent.strip;

    with (fixture)
    {
        parse(source).pass;
        assert(canonical(hyperGrammar.plainHyperGrammar) == expected);
    }
}

@("compare real direct option lowering with an expected hyper grammar")
unittest
{
    import gamma.input.epsilang.fixture : fixture;
    import std.string : outdent, strip;

    const source = `
        Tree = 'Tree.leaf' | 'Tree.empty'.
        Start: [ <+ 'Tree.leaf': Tree> 'a' ] <+ 'Tree.empty': Tree>.
        `.outdent.strip;
    auto expected = TestHyperGrammarBuilder();

    with (expected)
    {
        nonterminal("_1");
        signature("Start", "<+ Tree>");
        rule("Start <Tree.empty>:");
        rule("Start <Tree.leaf>: a");
    }
    with (fixture)
    {
        parse(source).pass;
        assertEqual(hyperGrammar.plainHyperGrammar, expected.hyperGrammar);
    }
}
