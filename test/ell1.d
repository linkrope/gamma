module test.ell1;

import std.file : write;
import std.path;
import test.helper;

@("compile left-recursion.eag")
unittest
{
    with (sandbox)
    {
        run!"%s %s --output-directory %s"(gamma, buildPath("example", "left-recursion.eag"), directory)
            .shouldFailWith("left recursion");
    }
}

@("ELL(1) evaluates EBNF rule applications in input order")
unittest
{
    with (sandbox)
    {
        write(buildPath(directory, "input"), `"a", "", "ab"`);
        run!"%s --sweep --space %s --output-directory %s"(
            gamma, buildPath("example", "ebnf.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        run!"cd %s && %s input"(directory, dotSlash("S")).shouldPassWith("^a , , a b $");
    }
}

@("ELL(1) parses spaced identifiers when regular marks are ignored")
unittest
{
    with (sandbox)
    {
        write(buildPath(directory, "input"), "DECL a b APPL a b");
        run!"%s --sweep -p --space %s --output-directory %s"(
            gamma, buildPath("example", "decl-appl.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        run!"cd %s && %s input"(directory, dotSlash("DeclAppl")).shouldPassWith("^ab ; $");
    }
}

@("Single-Sweep ELL(1) recovery skips alternatives that require an unproductive nonterminal")
unittest
{
    import std.string : outdent, strip;

    with (sandbox)
    {
        const name = buildPath(directory, "unproductive.eag");
        const eag = `
            S = .

            S <+ : S>: A | 'b'.
            A: 'a' A.
            `.outdent.strip;

        write(name, eag);
        write(buildPath(directory, "empty"), "");
        run!"%s --sweep --output-directory %s %s"(gamma, directory, name)
            .shouldPassWith("warn: A is unproductive", "grammar is single sweep");
        run!"cd %s && %s -v empty"(directory, dotSlash("S"))
            .shouldFailWith("symbol inserted: b", "errors detected: 1");
        run!"cd %s && echo a | %s"(directory, dotSlash("S"))
            .shouldFailWith("runtime error: call of unproductive nonterminal!");
    }
}

@("ELL(1) recovery reports a missing closing quote at end of input")
unittest
{
    with (sandbox)
    {
        write(buildPath(directory, "input"), `"a", "", "ab`);
        run!"%s --sweep --space %s --output-directory %s"(
            gamma, buildPath("example", "ebnf.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        run!"cd %s && %s < input"(directory, dotSlash("S"))
            .shouldFailWith(`syntax error, expected: "`, "errors detected: 1");
    }
}

@("ELL(1) recovery reports trailing input after a missing comma")
unittest
{
    with (sandbox)
    {
        write(buildPath(directory, "input"), `"a", "" "ab" a`);
        run!"%s --sweep --space %s --output-directory %s"(
            gamma, buildPath("example", "ebnf.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        run!"cd %s && %s < input"(directory, dotSlash("S"))
            .shouldFailWith("syntax error, expected: ,", "syntax error, end expected", "errors detected: 2");
    }
}

@("Single-Sweep or SOAG is selected when SLAG fails")
unittest
{
    with (sandbox)
    {
        run!"%s --generate %s --output-directory %s"(
            gamma, buildPath("example", "single-sweep.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        run!"%s --generate %s --output-directory %s"(
            gamma, buildPath("example", "non-oag1.eag"), directory)
            .shouldPassWith("grammar is SOAG");
    }
}

@("SOAG compiler preserves predicate evaluation and position")
unittest
{
    with (sandbox)
    {
        write(buildPath(directory, "input"), "a\nb\n");
        run!"%s --soag -o %s --output-directory %s"(
            gamma, buildPath("example", "predicate-order.eag"), directory).shouldPass;
        run!"cd %s && echo a a | %s"(directory, dotSlash("PredicateOrder")).shouldPassWith("^a$");
        run!"cd %s && %s input"(directory, dotSlash("PredicateOrder"))
            .shouldFailWith(`error: predicate Matches failed\ninput:1:1 a`);
    }
}
