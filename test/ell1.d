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

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 parses BNF with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s %s --space %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "bnf", "ab.eag"), directory)
                .shouldPassWith(evaluator.successMessage);
            run!"cd %s && echo a a b b | %s"(directory, dotSlash("S"))
                .shouldPassWith("^1 1 $");
            run!"cd %s && echo b a | %s"(directory, dotSlash("S"))
                .shouldFailWith("syntax error");
        }
    }
}

@("standalone ELL1 handles empty start with evaluator")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep %s --output-directory %s"(
            gamma, buildPath("example", "hello-world.eag"), directory).shouldPass;
        run!"cd %s && echo | %s"(directory, dotSlash("S"))
            .shouldPassWith("^Hello World!$");
    }
}

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 retains predicate evaluation with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s %s %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "predicate-order.eag"), directory)
                .shouldPass;
            run!"cd %s && echo a a | %s"(directory, dotSlash("PredicateOrder"))
                .shouldPassWith("^a$");
            run!"cd %s && echo a b | %s"(directory, dotSlash("PredicateOrder"))
                .shouldFail;
        }
    }
}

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
            run!"cd %s && echo 'a,,' | %s"(directory, dotSlash("S"))
                .shouldPassWith(evaluator.name == "SOAG" ? "^0$" : "^a , , $");
            run!"cd %s && echo 'b,a,b' | %s"(directory, dotSlash("S"))
                .shouldPassWith(evaluator.name == "SOAG" ? "^0$" : "^b , a , b $");
            run!"cd %s && echo 'a,b,a b b a' | %s"(directory, dotSlash("S"))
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
            run!"cd %s && echo 'x' | %s"(directory, dotSlash("S")).shouldPassWith("^ok $");
            run!"cd %s && echo 'a b c d x' | %s"(directory, dotSlash("S")).shouldPassWith("^ok $");
            run!"cd %s && echo 'b e d a b c d x' | %s"(directory, dotSlash("S")).shouldPassWith("^ok $");
            run!"cd %s && echo 'a b c x' | %s"(directory, dotSlash("S"))
                .shouldFailWith("syntax error, expected: d", "errors detected: 1");
            run!"cd %s && echo 'a b c' | %s"(directory, dotSlash("S"))
                .shouldFailWith("syntax error, expected: d", "errors detected: 1");
            run!"cd %s && echo 'a b c x a' | %s"(directory, dotSlash("S"))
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
            run!"cd %s && echo 'ba a' | %s"(directory, dotSlash("S")).shouldPassWith("^ok $");
            run!"cd %s && echo 'ba(*comment*)a' | %s"(directory, dotSlash("S")).shouldPassWith("^ok $");
            run!"cd %s && echo 'baa' | %s"(directory, dotSlash("S"))
                .shouldFailWith("syntax error, expected: a", "errors detected: 1");
            run!"%s %s %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-lexical-invalid.eag"), directory)
                .shouldFailWith("calls sub-token");
        }
    }
}

static foreach (evaluator; evaluators[1 .. $])
{
    @("standalone ELL1 ignores regular marks with " ~ evaluator.name)
    unittest
    {
        with (sandbox)
        {
            run!"%s -p %s --space %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-lexical.eag"), directory)
                .shouldFailWith("alternative completely shadowed");
            run!"%s -p %s --space %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-lexical-p.eag"), directory)
                .shouldPass;
            run!"cd %s && echo 'b a a c' | %s"(directory, dotSlash("S")).shouldPassWith("^ok $");
        }
    }
}

static foreach (evaluator; evaluators)
{
    @("ELL1 warns once and prioritizes earlier alternatives with " ~ evaluator.name)
    unittest
    {
        import std.algorithm : count, startsWith;
        import std.string : lineSplitter;

        with (sandbox)
        {
            const result = run!"%s %s %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "ell1-priority.eag"), directory)
                .shouldPassWith(evaluator.name == "SLAG" ? "director set conflict" : "alternative partially shadowed");

            assert(result.output.lineSplitter.count!(line => line.startsWith("warn:")) == 1, result.output);
            run!"cd %s && echo a x | %s"(directory, dotSlash("S")).shouldPass;
            run!"cd %s && echo b y | %s"(directory, dotSlash("S")).shouldPass;
            run!"cd %s && echo a y | %s"(directory, dotSlash("S")).shouldFailWith("syntax error");
        }
    }
}

@("default evaluator selection falls back to standalone ELL1")
unittest
{
    import std.file : readText;

    with (sandbox)
    {
        run!"%s -g %s --output-directory %s"(
            gamma, buildPath("example", "single-sweep.eag"), directory)
            .shouldPassWith("grammar is single sweep");
        assert(readText(buildPath(directory, "S.d")).matches("gamma.runtime.SyntaxTree"));
        run!"%s %s --output-directory %s"(
            gamma, buildPath("example", "single-sweep.eag"), directory).shouldPass;
        run!"cd %s && echo a b c d e | %s"(directory, dotSlash("S")).shouldPassWith("^$");
        run!"%s -g %s --output-directory %s"(
            gamma, buildPath("example", "non-oag2.eag"), directory)
            .shouldPassWith("grammar is SOAG");
        assert(readText(buildPath(directory, "S.d")).matches("gamma.runtime.SyntaxTree"));
        run!"%s %s --output-directory %s"(
            gamma, buildPath("example", "non-oag2.eag"), directory).shouldPass;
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

@("standalone compiler diagnoses a nullable lexical-tail repetition that includes separator lookahead")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep --space %s --output-directory %s"(
            gamma, buildPath("example", "ell1-nullable-tail.eag"), directory)
            .shouldFailWith("alternative completely shadowed");
    }
}

@("standalone compiler warns about shadowed optional and repeated bodies")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep %s --output-directory %s"(
            gamma, buildPath("example", "ell1-dead-operators.eag"), directory)
            .shouldPassWith("dead brackets", "dead braces", "useless brackets");
        run!"cd %s && echo b | %s"(directory, dotSlash("S")).shouldPassWith("^ok$");
        run!"cd %s && echo c | %s"(directory, dotSlash("S")).shouldPassWith("^ok$");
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
            run!"cd %s && echo 'a b' | %s"(directory, dotSlash("S")).shouldPassWith(`^a
b$`);
            run!"cd %s && echo 'b a' | %s"(directory, dotSlash("S")).shouldPassWith(`^b
a$`);
        }
    }

    @("standalone ELL1 preserves evaluator positions with " ~ evaluator.name)
    unittest
    {
        import std.file : write;

        with (sandbox)
        {
            write(buildPath(directory, "input"), "a\nb\n");
            run!"%s %s %s --output-directory %s"(
                gamma, evaluator.arguments, buildPath("example", "predicate-order.eag"), directory).shouldPass;
            run!"cd %s && %s input"(directory, dotSlash("PredicateOrder"))
                .shouldFailWith(evaluator.name == "SOAG" ? `error: predicate Matches failed\ninput:1:1 a`
                        : `error: predicate 'Matches' failed\ninput:1:1 a`);
        }
    }
}
