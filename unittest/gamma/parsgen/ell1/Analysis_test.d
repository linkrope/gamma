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
        assert(repetition !is null);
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

@("lexical boundary propagates separator follow through subtokens")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word stop");
        rule("Word", "Letter");
        rule("Letter", "a");
        starred("Word");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);

    assert(analysis.valid);
    assert(analysis.follow(grammar.rules[1].lhs.nonterminal).canFind(2));
    assert(analysis.follow(grammar.rules[2].lhs.nonterminal).canFind(2));
}

@("lexical tail overlap permits greedy repetition unless marks are ignored")
unittest
{
    import gamma.grammar.hyper.Operator : Operator;
    import gamma.grammar.Nonterminal : Nonterminal;
    import gamma.input.epsilang.fixture : fixture;
    import std.typecons : Yes;

    with (fixture)
    {
        parse("S <+'ok': result>: Word 'a'. Word*: 'b' {Letter} P. Letter: 'a'. P:. result = 'ok'.").pass;
        auto grammar = hyperGrammar.grammar;
        auto word = grammar.rules[1];
        auto analysis = new Analysis(grammar);
        auto repetition = cast(Operator) word.alternatives[0].rhs[1];

        assert(analysis.valid);
        assert(repetition !is null);
        auto nonterminal = cast(Nonterminal) analysis.symbolOf(repetition);

        assert(nonterminal !is null);
        assert(analysis.isLexicalTail(nonterminal));
        assert(analysis.exitDirector(repetition) == [2]);
        auto ignored = new Analysis(grammar, null, Yes.ignoreRegularMarks);
        assert(!ignored.valid);
        assert(!ignored.follow(word.lhs.nonterminal).canFind(2));
    }
}

@("lexical subtokens cannot be called by syntax")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word Letter");
        rule("Word", "Letter");
        rule("Letter", "a");
        starred("Word");
    }
    assert(!(new Analysis(builder.grammar)).valid);
}

@("nullable starred token invalidates grammar")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word b");
        rule("Word", "a");
        rule("Word");
        starred("Word");
    }
    assert(!(new Analysis(builder.grammar)).valid);
}

@("starred start symbol invalidates grammar")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a");
        starred("S");
    }
    assert(!(new Analysis(builder.grammar)).valid);
}

@("an option in a non-tail lexical call has no conflict exemption")
unittest
{
    import gamma.input.epsilang.fixture : fixture;

    with (fixture)
    {
        parse("S <+'ok': result>: Word. Word*: A 'a'. A: ['a']. result = 'ok'.").pass;
        auto grammar = hyperGrammar.grammar;
        auto analysis = new Analysis(grammar);
        auto nonterminal = grammar.rules[2].lhs.nonterminal;

        assert(!analysis.valid);
        assert(analysis.isLexical(nonterminal));
        assert(!analysis.isLexicalTail(nonterminal));
    }
}
