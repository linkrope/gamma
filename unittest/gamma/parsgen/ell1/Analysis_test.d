module gamma.parsgen.ell1.Analysis_test;

import gamma.grammar.Grammar : Grammar;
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
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A a");
        rule("A", "a");
        rule("A", "b");
        rule("A");
        option("A");
    }
    auto grammar = builder.grammar;
    auto rule = grammar.rules[1];
    auto analysis = new Analysis(grammar);

    assert(!analysis.valid);
    assert(analysis.director(rule.alternatives.front) == [3]);
    assert(analysis.director(rule.alternatives[1]) == [4]);
    assert(analysis.exitDirector(rule.lhs.nonterminal).empty);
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

@("lexical tail remains greedy when followed by a predicate")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word a");
        rule("Word", "b _1 P");
        rule("_1", "Letter _1");
        rule("_1");
        rule("Letter", "a");
        rule("P");
        starred("Word");
        repetition("_1");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto repetition = grammar.rules[2].lhs.nonterminal;

    assert(analysis.valid);
    assert(analysis.isLexicalTail(repetition));
    assert(analysis.exitDirector(repetition) == [2]);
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
    const source = generatedParser(grammar, analysis);

    assert(source.canFind("S.Get = &S.Get3;"));
    assert(source.canFind("if (token == S.whitespace) advance();"));
    assert(source.canFind("S.Get = &S.Get2;"));
    assert(source.canFind("case 2: break iterations;"));
    assert(source.canFind("frames ~= RepetitionFrame(1, children, position);"));
    assert(!(new Analysis(grammar, Yes.ignoreRegularMarks)).valid);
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

@("priority and redundant operators produce distinct generated decisions")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a x");
        rule("S", "Choice y");
        rule("S", "_4 c");
        rule("S", "_2 d");
        rule("S", "e");
        rule("S", "_3 e");
        rule("Choice", "a");
        rule("Choice", "b");
        rule("_1", "a");
        rule("_1");
        rule("_2", "a _2");
        rule("_2");
        rule("_3", "f");
        rule("_3");
        rule("_4", "_1");
        group("_4");
        option("_1");
        repetition("_2");
        option("_3");
    }
    auto grammar = builder.grammar;

    logger.clear;

    auto analysis = new Analysis(grammar);
    auto start = grammar.ruleOf(grammar.startSymbol);

    assert(analysis.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("dead brackets")));
    assert(logger.entries.canFind!(entry => entry.message.canFind("dead braces")));
    assert(logger.entries.canFind!(entry => entry.message.canFind("useless brackets")));
    assert(logger.entries.count!(entry => entry.level == Level.warn) == 7);
    assert(analysis.director(start.alternatives[0]) == [3]);
    assert(analysis.director(start.alternatives[1]) == [9]);
    assert(analysis.director(start.alternatives[2]) == [6]);
    assert(analysis.director(start.alternatives[3]) == [7]);
    assert(analysis.director(start.alternatives[4]) == [8]);
    assert(analysis.director(start.alternatives[5]) == [10]);

    const source = generatedParser(grammar, analysis);

    assert(source.canFind("case 3: {"));
    assert(source.canFind("return ruleNode(6, children, position);"));
    assert(source.canFind("case 6: {"));
    assert(source.canFind("return ruleNode(3, children, position);"));
    assert(source.canFind("case 7: {"));
    assert(source.canFind("return ruleNode(4, children, position);"));
    assert(source.canFind("if ([6].canFind(token)) return ruleNode(2, null, S.Pos);"));
    assert(source.canFind("case 7: break iterations;"));
    assert(source.canFind("if ([8].canFind(token)) return ruleNode(2, null, S.Pos);"));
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
    auto analysis = new Analysis(grammar, Yes.ignoreRegularMarks);
    auto repetition = grammar.rules[2];

    assert(analysis.valid);
    assert(!analysis.isLexical(grammar.rules[1].lhs.nonterminal));
    assert(analysis.exitDirector(repetition.lhs.nonterminal) == [3]);

    const source = generatedParser(grammar, analysis);

    assert(!source.canFind("S.Get = &S.Get3;"));
    assert(source.canFind("case 3: break iterations;"));
}

@("converting a lowered grammar preserves EBNF metadata")
unittest
{
    import gamma.grammar.hyper.EBNFConverter : convert;
    import gamma.grammar.hyper.GrammarDiff : diff;
    import gamma.input.epsilang.fixture : fixture;

    auto input = fixture;

    input.parse("S <+'ok': result>: A 'c'. A: { ['a'] ('b' | 'd') }. result = 'ok'.").pass;

    auto plain = input.hyperGrammar.plainHyperGrammar.grammar;
    auto converted = plain.convert;
    auto analysis = new Analysis(converted);
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A c");
        rule("A", "_3 _4 A");
        rule("A");
        rule("_3", "a");
        rule("_3");
        rule("_4", "b");
        rule("_4", "d");
        nonterminal("_2");
        repetition("A");
        option("_3");
        group("_4");
    }
    auto expected = builder.grammar;
    const difference = diff(converted, expected);

    assert(difference.empty, difference);
    assert(analysis.valid);
    foreach (ruleIndex, rule; converted.rules)
        assert(rule.lowering == expected.rules[ruleIndex].lowering);

    auto repetition = converted.rules[1];

    assert(repetition.exitAlternative.rhs.empty);
    assert(repetition.bodyRhs(repetition.alternatives.front).length == 2);
    assert(analysis.director(converted.rules[1].alternatives.front).length == 3);
}

@("lowered rule body queries preserve qualifiers and copy their arrays")
unittest
{
    import gamma.grammar.Alternative : Alternative;
    import gamma.grammar.Node : Node;

    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a S");
        rule("S");
        repetition("S");
    }
    auto grammar = builder.grammar;
    auto rule = grammar.ruleOf(grammar.startSymbol);
    const readOnlyRule = rule;
    auto readOnlyAlternatives = readOnlyRule.bodyAlternatives;
    auto readOnlyOccurrences = readOnlyRule.bodyRhs(readOnlyAlternatives.front);
    auto alternatives = rule.bodyAlternatives;
    auto occurrences = rule.bodyRhs(alternatives.front);

    static assert(is(typeof(readOnlyAlternatives) == const(Alternative)[]));
    static assert(is(typeof(readOnlyOccurrences) == const(Node)[]));
    static assert(is(typeof(alternatives) == Alternative[]));
    static assert(is(typeof(occurrences) == Node[]));
    assert(readOnlyAlternatives.front is alternatives.front);
    assert(readOnlyOccurrences.front is occurrences.front);

    alternatives.front = null;
    occurrences.front = null;

    assert(rule.bodyAlternatives.front is readOnlyAlternatives.front);
    assert(rule.bodyRhs(rule.bodyAlternatives.front).front is readOnlyOccurrences.front);
}

@("calls to nonproductive nonterminals generate a runtime error")
unittest
{
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a");
        rule("S", "Dead");
        rule("Dead", "b Dead");
        rule("Dead", "c Dead");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);

    assert(analysis.valid);
    assert(analysis.isGenerated(grammar.startSymbol));
    assert(!analysis.isGenerated(grammar.rules[1].lhs.nonterminal));
    assert(analysis.director(grammar.rules.front.alternatives[1]) == [4, 5]);

    const source = generatedParser(grammar, analysis);

    assert(source.canFind(`throw new Exception("runtime error: call of nonproductive nonterminal!");`));
    assert(!source.canFind("SyntaxTreeNode parse1()"));
}

@("generated rule nodes preserve child order and alternative numbers")
unittest
{
    import std.string : indexOf;

    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Value Value");
        rule("Value", "a");
        rule("Value", "b");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    const source = generatedParser(grammar, analysis);
    const firstCall = source.indexOf("children ~= parse1();");

    assert(firstCall >= 0);
    const secondCall = source.indexOf("children ~= parse1();", cast(size_t) firstCall + 1);
    const parent = source.indexOf("return ruleNode(1, children, position);");

    assert(secondCall > firstCall && parent > secondCall);

    const firstCase = source.indexOf("case 3: {");
    const firstAlternative = source.indexOf("return ruleNode(1, children, position);", cast(size_t) firstCase);
    const secondCase = source.indexOf("case 4: {");
    const secondAlternative = source.indexOf("return ruleNode(2, children, position);", cast(size_t) secondCase);

    assert(firstCase > parent && firstAlternative > firstCase);
    assert(secondCase > firstAlternative && secondAlternative > secondCase);
}

/** Returns generated parser source without compiling or running the compiler. */
private string generatedParser(Grammar grammar, Analysis analysis)
{
    import gamma.parsgen.ell1.CodeGenerator : generateParser;
    import std.file : mkdir, readText, rmdirRecurse, tempDir;
    import std.path : buildPath;
    import std.uuid : randomUUID;

    const directory = buildPath(tempDir, randomUUID.toString);

    mkdir(directory);
    scope (exit)
        rmdirRecurse(directory);

    return readText(generateParser(grammar, analysis, directory, 0));
}
