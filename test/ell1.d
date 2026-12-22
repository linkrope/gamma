module test.ell1;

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

@("all compiler backends use fixed generated module names")
unittest
{
    import std.algorithm : canFind;
    import std.file : readText;
    import std.format : format;
    import std.json : parseJSON;

    foreach (arguments; ["--slag", "--sweep", "--soag", "--lalr --sweep"])
    {
        with (sandbox)
        {
            run!"%s %s -g %s --output-directory %s"(
                gamma, arguments, buildPath("example", "hello-world.eag"), directory).shouldPass;
            assert(readText(buildPath(directory, "Lexer.d")).matches("^module Lexer;"));
            assert(readText(buildPath(directory, "Parser.d")).matches(`import[^\n]*\bLexer\b`));
            const recipe = readText(buildPath(directory, "dub.json")).parseJSON;

            assert(recipe["targetName"].str == "S");
            assert(readText(buildPath(directory, "Parser.d")).matches("^module Parser;"));
            assert(recipe["sourceFiles"].array.canFind!(file => file.str == "Lexer.d"));
            if (arguments != "--slag")
                assert(readText(buildPath(directory, "Evaluator.d")).matches("^module Evaluator;"));
            if (arguments == "--lalr --sweep")
            {
                foreach (moduleName; ["LRTables", "LexerTables", "SyntaxTreeWriter"])
                {
                    const source = readText(buildPath(directory, format!"%s.d"(moduleName)));

                    assert(source.matches(format!"^module %s;"(moduleName)));
                }
            }
        }
    }
}

static foreach (evaluator; evaluators[1 .. $])
{
    @("ELL(1) EBNF rule applications and recovery with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s %s --space %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ebnf.eag"), directory)
                .shouldPass;
            runWithInput(directory, "a,,")
                .shouldPassWith(evaluator.name == "SOAG" ? "^0$" : "^a , , $");
            runWithInput(directory, "b,a,b")
                .shouldPassWith(evaluator.name == "SOAG" ? "^0$" : "^b , a , b $");
            runWithInput(directory, "a,b,a b b a")
                .shouldPassWith(evaluator.name == "SOAG" ? "^0$" : "^a , b , a b b a $");
            runWithInput(directory, `"a", "", "ab"`)
                .shouldPassWith(evaluator.name == "SOAG" ? "^0$" : "^a , , a b $");
            runWithInput(directory, `"a", "" "ab"`)
                .shouldFailWith("syntax error, expected: ,", "errors detected: 1");
            runWithInput(directory, `"a", "", "ab`)
                .shouldFailWith(`syntax error, expected: "`, "errors detected: 1");
            runWithInput(directory, `"a", "" "ab" a`)
                .shouldFailWith("syntax error, expected: ,", "syntax error, end expected", "errors detected: 2");
        }
    }
}

@("default evaluator selection falls back to ELL(1)")
unittest
{
    import std.file : readText;

    with (sandbox)
    {
        run!"%s %s --output-directory %s"(
            gamma, buildPath("example", "single-sweep.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        assert(readText(buildPath(directory, "Parser.d")).matches("gamma.runtime.SyntaxTree"));
        run!"cd %s && echo a b c d e | %s"(directory, dotSlash("S")).shouldPassWith("^$");
        run!"%s %s --output-directory %s"(
            gamma, buildPath("example", "non-oag2.eag"), directory)
            .shouldPassWith("grammar is SOAG");
        assert(readText(buildPath(directory, "Parser.d")).matches("gamma.runtime.SyntaxTree"));
        run!"cd %s && echo b c c | %s"(directory, dotSlash("S")).shouldPassWith("^0$");
    }
}

@("generated compiler handles help and multiple input files")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep %s --output-directory %s"(
            gamma, buildPath("example", "hello-world.eag"), directory).shouldPass;
        run!"cd %s && %s --help"(directory, dotSlash("S")).shouldPassWith("Usage:", "Compile each file");
        run!"cd %s && %s --unknown"(directory, dotSlash("S")).shouldFailWith("Unrecognized option");
        run!"cd %s && touch first second && %s first second"(directory, dotSlash("S"))
            .shouldPassWith("Hello World![\\s\\S]*Hello World!");
    }
}

@("SOAG compiler preserves predicate evaluation and position")
unittest
{
    import std.file : write;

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

private Result runWithInput(string directory, string input)
{
    import std.file : write;

    write(buildPath(directory, "input"), input);
    return run!"cd %s && %s < input"(directory, dotSlash("S"));
}
