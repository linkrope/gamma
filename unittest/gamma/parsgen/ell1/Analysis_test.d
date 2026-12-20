module gamma.parsgen.ell1.Analysis_test;

import gamma.grammar.TestGrammarBuilder;
import gamma.parsgen.ell1.Analysis;
import log : Level, logger;
import std.algorithm : canFind, count;
import std.range : empty, front;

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

@("earlier alternatives retain overlapping lookahead and warn once")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a x");
        rule("S", "Choice y");
        rule("Choice", "a");
        rule("Choice", "b");
    }
    auto grammar = builder.grammar;

    logger.clear;

    auto analysis = new Analysis(grammar);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(analysis.valid);
    assert(analysis.director(rule.alternatives.front) == [3]);
    assert(analysis.director(rule.alternatives[1]) == [6]);
    assert(logger.entries.count!(entry => entry.level == Level.warn) == 1);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative partially shadowed")));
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

    logger.clear;

    auto analysis = new Analysis(grammar);

    assert(analysis.isPredicate(grammar.symbol("P")));
    assert(!analysis.isPredicate(grammar.startSymbol));
    assert(!analysis.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("repetition body sees continuation and exit through nested option")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "_1 c");
        rule("_1", "_2 b _1");
        rule("_1");
        rule("_2", "a");
        rule("_2");
        repetition("_1");
        option("_2");
    }
    auto grammar = builder.grammar;
    auto repetition = grammar.rules[1];
    auto body = repetition.alternatives.front;
    auto analysis = new Analysis(grammar);

    assert(analysis.valid);
    assert(analysis.first(repetition.lhs.nonterminal).canFind(4));
    assert(analysis.first(repetition.lhs.nonterminal).canFind(5));
    assert(analysis.follow(repetition.lhs.nonterminal) == [3]);
    assert(analysis.follow(body.rhs.front) == [4]);
    assert(analysis.follow(body.rhs[1]).canFind(3));
    assert(analysis.follow(body.rhs[1]).canFind(4));
    assert(analysis.follow(body.rhs[1]).canFind(5));
    assert(analysis.exitDirector(repetition.lhs.nonterminal) == [3]);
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
    logger.clear;

    assert(!(new Analysis(builder.grammar)).valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("calls sub-token")));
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
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word");
        rule("Word", "A a");
        rule("A", "a");
        rule("A");
        starred("Word");
        option("A");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto nonterminal = grammar.rules[2].lhs.nonterminal;

    assert(!analysis.valid);
    assert(analysis.isLexical(nonterminal));
    assert(!analysis.isLexicalTail(nonterminal));
}

@("lowered lexical repetition retains its greedy exit decision")
unittest
{
    import std.typecons : Yes;

    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word a");
        rule("Word", "b _1");
        rule("_1", "Letter _1");
        rule("_1");
        rule("Letter", "a");
        starred("Word");
        repetition("_1");
    }
    auto grammar = builder.grammar;

    logger.clear;

    auto analysis = new Analysis(grammar);
    auto repetition = grammar.rules[2];

    assert(analysis.valid);
    assert(analysis.isLexicalTail(grammar.rules[3].lhs.nonterminal));
    assert(analysis.director(repetition.alternatives[1]) == [2]);
    assert(analysis.exitDirector(repetition.lhs.nonterminal) == [2]);
    assert(!logger.entries.canFind!(entry => entry.level == Level.warn));
    assert(!(new Analysis(grammar, null, Yes.ignoreRegularMarks)).valid);
}

@("lowered nullable repetition reports the ELL1 conflict without generated left recursion")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word a");
        rule("Word", "b _1");
        rule("_1", "_2 _1");
        rule("_1");
        rule("_2", "a");
        rule("_2");
        starred("Word");
        repetition("_1");
        option("_2");
    }
    auto grammar = builder.grammar;

    logger.clear;

    auto analysis = new Analysis(grammar);
    auto repetition = grammar.rules[2];

    assert(!analysis.valid);
    assert(analysis.director(repetition.alternatives.front) == [3]);
    assert(analysis.exitDirector(repetition.lhs.nonterminal).empty);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
    assert(!logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("lowered repetition distinguishes explicit left recursion from generated continuation")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A b");
        rule("A", "A a A");
        rule("A");
        repetition("A");
    }
    logger.clear;

    assert(!(new Analysis(builder.grammar)).valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("lowered operators warn when preceding decisions make them redundant")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a");
        rule("S", "_4 b");
        rule("S", "_2 c");
        rule("S", "d");
        rule("S", "_3 d");
        rule("_1", "a");
        rule("_1");
        rule("_2", "a _2");
        rule("_2");
        rule("_3", "e");
        rule("_3");
        rule("_4", "_1");
        group("_4");
        option("_1");
        repetition("_2");
        option("_3");
    }
    logger.clear;

    auto analysis = new Analysis(builder.grammar);

    assert(analysis.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("dead brackets")));
    assert(logger.entries.canFind!(entry => entry.message.canFind("dead braces")));
    assert(logger.entries.canFind!(entry => entry.message.canFind("useless brackets")));
    assert(logger.entries.count!(entry => entry.level == Level.warn) == 6);
}

@("ignoring regular marks accepts an unambiguous repetition without separator lookahead")
unittest
{
    import std.typecons : Yes;

    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word c");
        rule("Word", "b _1");
        rule("_1", "Letter _1");
        rule("_1");
        rule("Letter", "a");
        starred("Word");
        repetition("_1");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar, null, Yes.ignoreRegularMarks);
    auto repetition = grammar.rules[2];

    assert(analysis.valid);
    assert(!analysis.isLexical(grammar.rules[1].lhs.nonterminal));
    assert(analysis.exitDirector(repetition.lhs.nonterminal) == [3]);
}
