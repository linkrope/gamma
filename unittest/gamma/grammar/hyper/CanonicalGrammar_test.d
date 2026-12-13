module gamma.grammar.hyper.CanonicalGrammar_test;

import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;
import gamma.grammar.hyper.CanonicalGrammar : canonical;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.input.epsilang.fixture : fixture;
import std.string : outdent, strip;

@("plain and affix-free hyper grammars have the same canonical text")
unittest
{
    auto plainGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("S", "a A");
            rule("A");

            return grammar;
        }
    }

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a A");
            rule("A");

            return hyperGrammar;
        }
    }

    assert(canonical(plainGrammar) == canonical(testGrammar));
}

@("plain and affix-free hyper grammars agree on names with umlauts")
unittest
{
    auto plainGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("Ä", "ä Ö ü");
            rule("Ö");

            return grammar;
        }
    }

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("Ä", "ä Ö ü");
            rule("Ö");

            return hyperGrammar;
        }
    }

    assert(canonical(plainGrammar) == canonical(testGrammar));
}

@("canonical text ignores rule, alternative, and declaration order")
unittest
{
    auto actual()
    {
        with (TestGrammarBuilder())
        {
            rule("S", "B A");
            rule("B", "b");
            rule("A", "a");
            rule("A", "z");
            nonterminal("Unused");
            nonterminal("Missing");

            return grammar;
        }
    }

    auto expected()
    {
        with (TestGrammarBuilder())
        {
            nonterminal("Missing");
            nonterminal("Unused");
            rule("S", "B A");
            rule("A", "z");
            rule("A", "a");
            rule("B", "b");

            return grammar;
        }
    }

    assert(canonical(actual) == canonical(expected));
}

@("canonical text puts the start rule before other rules")
unittest
{
    import std.algorithm : startsWith;

    with (TestGrammarBuilder())
    {
        rule("S", "A");
        rule("A", "a");

        assert(canonical(grammar).startsWith("S"));
    }
}

@("canonical text distinguishes right-hand side symbol order")
unittest
{
    auto testGrammar(string rhs)
    {
        with (TestGrammarBuilder())
        {
            rule("S", rhs);

            return grammar;
        }
    }

    assert(canonical(testGrammar("a b")) != canonical(testGrammar("b a")));
}

@("canonical text preserves duplicate alternatives")
unittest
{
    with (TestGrammarBuilder())
    {
        rule("S", "a");

        const withoutDuplicate = canonical(grammar);

        rule("S", "a");

        assert(canonical(grammar) != withoutDuplicate);
    }
}

@("canonical text distinguishes starred nonterminals")
unittest
{
    with (TestGrammarBuilder())
    {
        rule("S", "A");
        rule("A", "a");

        const withoutStar = canonical(grammar);

        lexical("A");

        assert(canonical(grammar) != withoutStar);
    }
}

@("canonical text distinguishes unused nonterminals without rules")
unittest
{
    with (TestGrammarBuilder())
    {
        rule("S", "a");

        const withoutUnused = canonical(grammar);

        nonterminal("Unused");

        assert(canonical(grammar) != withoutUnused);
    }
}

@("canonical text distinguishes affix directions")
unittest
{
    auto testGrammar(string declaration)
    {
        with (TestHyperGrammarBuilder())
        {
            signature("S", declaration);
            rule("S <Tree.leaf>");

            return hyperGrammar;
        }
    }

    assert(canonical(testGrammar("<+ Tree>")) != canonical(testGrammar("<- Tree>")));
}

@("canonical text distinguishes the order of affix arguments")
unittest
{
    auto testGrammar(string lhs)
    {
        with (TestHyperGrammarBuilder())
        {
            signature("S", "<+ Tree, + Tree>");
            rule(lhs);

            return hyperGrammar;
        }
    }

    const actual = canonical(testGrammar("S <Tree.left, Tree.right>"));
    const expected = canonical(testGrammar("S <Tree.right, Tree.left>"));

    assert(actual != expected);
}

@("canonical text distinguishes affix child order")
unittest
{
    auto testGrammar(string lhs)
    {
        with (TestHyperGrammarBuilder())
        {
            signature("S", "<+ Tree>");
            rule(lhs);

            return hyperGrammar;
        }
    }

    const actual = canonical(testGrammar("S <Tree.add(Tree.left, Tree.right)>"));
    const expected = canonical(testGrammar("S <Tree.add(Tree.right, Tree.left)>"));

    assert(actual != expected);
}

@("canonical text distinguishes commas inside affix forms from argument boundaries")
unittest
{
    import std.format : format;

    auto testGrammar(string first, string second)
    {
        const source = `
            Tree = 'a, b' | 'b, c' | 'a' | 'c'.
            S <+ '%s': Tree, + '%s': Tree>: 'a'.
            `.outdent.strip.format(first, second);

        with (fixture)
        {
            parse(source).pass;

            return hyperGrammar;
        }
    }

    assert(canonical(testGrammar("a, b", "c")) != canonical(testGrammar("a", "b, c")));
}

@("canonical text distinguishes a Unicode terminal from a nonterminal with the same name")
unittest
{
    import std.format : format;

    auto testGrammar(string rhs)
    {
        const source = `
            S: %s.
            Ä: 'ä'.
            `.outdent.strip.format(rhs);

        with (fixture)
        {
            parse(source).pass;

            return hyperGrammar;
        }
    }

    assert(canonical(testGrammar("'Ä'")) != canonical(testGrammar("Ä")));
}

@("comparison reports the expected and actual rule lines")
unittest
{
    import core.exception : AssertError;
    import gamma.grammar.hyper.CanonicalGrammar : assertEqual;
    import std.algorithm : any, canFind, startsWith;
    import std.exception : collectException;
    import std.string : splitLines;

    auto testGrammar(string rhs)
    {
        with (TestGrammarBuilder())
        {
            rule("S", rhs);

            return grammar;
        }
    }

    auto actual = testGrammar("actual");
    auto expected = testGrammar("expected");
    const error = collectException!AssertError(assertEqual(actual, expected));

    assert(error !is null);

    const lines = error.msg.splitLines;

    assert(lines.any!(line => line.startsWith("-") && line.canFind("S") && line.canFind("expected")));
    assert(lines.any!(line => line.startsWith("+") && line.canFind("S") && line.canFind("actual")));
}
