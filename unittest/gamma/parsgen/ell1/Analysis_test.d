module gamma.parsgen.ell1.Analysis_test;

import gamma.grammar.TestGrammarBuilder;
import gamma.parsgen.ell1.Analysis;
import std.algorithm : canFind;

@("nullable prefix and follow determine directors")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A b");
        rule("A", "a");
        rule("A");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto rule = grammar.rules[1];

    assert(analysis.valid);
    assert(analysis.first(grammar.startSymbol).canFind(3));
    assert(analysis.first(grammar.startSymbol).canFind(4));
    assert(analysis.follow(rule.lhs.nonterminal) == [3]);
    assert(analysis.director(rule.alternatives[1]) == [3]);
    auto startAlternative = grammar.ruleOf(grammar.startSymbol).alternatives[0];
    assert(analysis.follow(startAlternative.rhs[0]) == [3]);
    assert(analysis.follow(startAlternative.rhs[1]) == [0]);
}

@("earlier alternatives retain overlapping lookahead")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a");
        rule("S", "A");
        rule("A", "a");
        rule("A", "b");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(analysis.valid);
    assert(analysis.director(rule.alternatives[0]) == [3]);
    assert(analysis.director(rule.alternatives[1]) == [4]);
}

@("complete shadowing invalidates the grammar")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a");
        rule("S", "a b");
    }
    auto analysis = new Analysis(builder.grammar);

    assert(!analysis.valid);
}

@("left recursion through nullable prefix invalidates the grammar")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "P S a");
        rule("S", "b");
        rule("P");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);

    assert(analysis.isPredicate(grammar.symbol("P")));
    assert(!analysis.isPredicate(grammar.startSymbol));
    assert(!analysis.valid);
}

@("repetition body sees continuation and exit through nested option")
unittest
{
    import gamma.grammar.hyper.Operator : Operator;
    import gamma.input.epsilang.fixture : fixture;

    with (fixture)
    {
        parse("S <+'ok': result>: { ['a'] 'b' } 'c'. result = 'ok'.").pass;
        auto grammar = hyperGrammar.grammar;
        auto repetition = cast(Operator) grammar.ruleOf(grammar.startSymbol).alternatives[0].rhs[0];
        auto body = repetition.rule.alternatives[0];
        auto analysis = new Analysis(grammar);

        assert(analysis.valid);
        assert(analysis.first(repetition).canFind(3));
        assert(analysis.first(repetition).canFind(4));
        assert(analysis.follow(repetition) == [5]);
        assert(analysis.follow(body.rhs[0]) == [4]);
        assert(analysis.follow(body.rhs[1]).canFind(3));
        assert(analysis.follow(body.rhs[1]).canFind(4));
        assert(analysis.follow(body.rhs[1]).canFind(5));
        assert(analysis.exitDirector(repetition) == [5]);
    }
}

@("direct named option retains the implicit exit decision")
unittest
{
    import gamma.grammar.hyper.Operator : directNamedOperator;
    import gamma.input.epsilang.fixture : fixture;

    with (fixture)
    {
        parse("S <+'ok': result>: A 'a'. A: ['a' | 'b']. result = 'ok'.").pass;
        auto grammar = hyperGrammar.grammar;
        auto rule = grammar.rules[1];
        auto operator = rule.directNamedOperator;
        auto analysis = new Analysis(grammar);

        assert(operator !is null);
        assert(!analysis.valid);
        assert(analysis.symbolOf(operator) is rule.lhs.nonterminal);
        assert(analysis.entryDirector(operator).canFind(3));
        assert(analysis.entryDirector(operator).canFind(4));
        assert(analysis.exitDirector(operator).length == 0);
    }
}
