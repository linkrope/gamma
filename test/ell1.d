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
