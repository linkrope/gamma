module test.ell1;

import std.path;
import test.helper;

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 EBNF rule applications with " ~ evaluator.name)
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
        }
    }
}

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 nested repetition and groups with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s %s --space %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ebnf-nested.eag"), directory)
                .shouldPass;
            runWithInput(directory, "x").shouldPassWith("^ok $");
            runWithInput(directory, "a b c d x").shouldPassWith("^ok $");
            runWithInput(directory, "b e d a b c d x").shouldPassWith("^ok $");
            runWithInput(directory, "a b c x")
                .shouldFailWith("syntax error, expected: d", "errors detected: 1");
            runWithInput(directory, "a b c")
                .shouldFailWith("syntax error, expected: d", "errors detected: 1");
            runWithInput(directory, "a b c x a")
                .shouldFailWith("syntax error, expected: d", "syntax error, end expected", "errors detected: 2");
        }
    }
}

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 lexical boundaries with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s %s --space %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-lexical.eag"), directory)
                .shouldPass;
            runWithInput(directory, "ba a").shouldPassWith("^ok $");
            runWithInput(directory, "ba(*comment*)a").shouldPassWith("^ok $");
            runWithInput(directory, "baa")
                .shouldFailWith("syntax error, expected: a", "errors detected: 1");
        }
    }
}

@("standalone ELL1 ignores regular marks when generating the compiler")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep -p --space %s --output-directory %s"(
            gamma, buildPath("example", "ell1-lexical-p.eag"), directory).shouldPass;
        runWithInput(directory, "b a a c").shouldPassWith("^ok $");
    }
}

static foreach (evaluator; evaluators[0 .. 2])
{
    @("ELL1 executes prioritized choices and redundant operators with " ~ evaluator.name)
    unittest
    {
        import std.algorithm : count, startsWith;
        import std.string : lineSplitter;

        with (sandbox)
        {
            const result = run!"%s %s %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-priority.eag"), directory)
                .shouldPassWith(evaluator.name == "SLAG" ? "director set conflict" : "alternative partially shadowed",
                    "dead brackets", "dead braces", "useless brackets");

            assert(result.output.lineSplitter.count!(line => line.startsWith("warn:")) == 7, result.output);
            runWithInput(directory, "a x").shouldPass;
            runWithInput(directory, "b y").shouldPass;
            runWithInput(directory, "a y").shouldFailWith("syntax error");
            runWithInput(directory, "c").shouldPass;
            runWithInput(directory, "d").shouldPass;
            runWithInput(directory, "f e").shouldPass;
        }
    }
}

@("default evaluator selection falls back to standalone ELL1")
unittest
{
    import std.file : readText;

    with (sandbox)
    {
        run!"%s %s --output-directory %s"(
            gamma, buildPath("example", "single-sweep.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        assert(readText(buildPath(directory, "S.d")).matches("gamma.runtime.SyntaxTree"));
        run!"cd %s && echo a b c d e | %s"(directory, dotSlash("S")).shouldPassWith("^$");
        run!"%s %s --output-directory %s"(
            gamma, buildPath("example", "non-oag2.eag"), directory)
            .shouldPassWith("grammar is SOAG");
        assert(readText(buildPath(directory, "S.d")).matches("gamma.runtime.SyntaxTree"));
        run!"cd %s && echo b c c | %s"(directory, dotSlash("S")).shouldPassWith("^0$");
    }
}

@("standalone compiler handles help and multiple input files")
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

@("standalone compiler rejects a call to a nonproductive nonterminal")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep %s --output-directory %s"(
            gamma, buildPath("example", "ell1-nonproductive.eag"), directory).shouldPass;
        run!"cd %s && echo a | %s"(directory, dotSlash("S")).shouldPassWith("^ok$");
        run!"cd %s && echo b | %s"(directory, dotSlash("S"))
            .shouldFailWith("runtime error: call of nonproductive nonterminal");
    }
}

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 preserves syntax tree child order and alternative numbers with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s %s %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-tree-order.eag"), directory).shouldPass;
            runWithInput(directory, "a b").shouldPassWith(`^a
b$`);
            runWithInput(directory, "b a").shouldPassWith(`^b
a$`);
        }
    }
}

@("standalone SOAG compiler preserves predicate evaluation and position")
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
