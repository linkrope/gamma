module gamma.parsgen.ell1.Analysis_test;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.grammar.TestGrammarBuilder : symbol;
import gamma.parsgen.ell1.Analysis;
import log : Level, logger;
import std.algorithm : canFind, count, equal;
import std.range : empty, front;

@("nullable prefix and follow determine directors")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A b");
        rule("A", "a");
        rule("A");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto rule = analysis.ruleOf(grammar.nonterminals[1]);

    assert(analysis.valid);
    assert(analysis.first(grammar.startSymbol)[3]);
    assert(analysis.first(grammar.startSymbol)[4]);
    assert(analysis.follow(rule.lhs.nonterminal).bitsSet.equal([3]));
    assert(analysis.director(rule.alternatives[1]).bitsSet.equal([3]));
    auto startAlternative = grammar.ruleOf(grammar.startSymbol).alternatives[0];
    assert(analysis.follow(startAlternative.rhs[0]).bitsSet.equal([3]));
    assert(analysis.follow(startAlternative.rhs[1]).bitsSet.equal([0]));
}

@("earlier alternatives retain overlapping lookahead and warn once")
unittest
{
    TestHyperGrammarBuilder builder;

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
    assert(analysis.director(rule.alternatives.front).bitsSet.equal([3]));
    assert(analysis.director(rule.alternatives[1]).bitsSet.equal([6]));
    assert(logger.entries.count!(entry => entry.level == Level.warn) == 1);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative partially shadowed")));
}

@("token sets span machine words and queries return independent copies")
unittest
{
    import gamma.lexgen.Token : firstUserToken;
    import gamma.parsgen.ell1.Recovery : Recovery;
    import std.format : format;

    enum choiceCount = size_t.sizeof * 8 + 3;
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Choice Tail");
        foreach (index; 0 .. choiceCount)
            rule("Choice", format!"t%c%c"(cast(char)('a' + index / 26), cast(char)('a' + index % 26)));
        rule("Tail", "z");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto choice = analysis.ruleOf(grammar.nonterminals[1]);
    auto start = grammar.rules.front.alternatives.front;
    auto recovery = new Recovery(grammar, analysis);
    const lastChoiceToken = firstUserToken + choiceCount - 1;
    const tailToken = lastChoiceToken + 1;
    auto first = analysis.first(grammar.startSymbol);
    auto synchronization = recovery.synchronization(start.rhs.front);

    assert(analysis.valid);
    assert(first.length == tailToken + 1);
    assert(first.count == choiceCount);
    assert(first[firstUserToken] && first[lastChoiceToken]);
    assert(analysis.follow(choice.lhs.nonterminal).bitsSet.equal([tailToken]));
    assert(analysis.director(choice.alternatives[$ - 1]).bitsSet.equal([lastChoiceToken]));
    assert(synchronization[tailToken]);

    first[lastChoiceToken] = false;
    synchronization[tailToken] = false;

    assert(analysis.first(grammar.startSymbol)[lastChoiceToken]);
    assert(recovery.synchronization(start.rhs.front)[tailToken]);
}

@("complete shadowing invalidates the grammar")
unittest
{
    TestHyperGrammarBuilder builder;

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
    import std.exception : collectException;
    import std.typecons : No;

    TestHyperGrammarBuilder builder;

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

    const error = collectException(generateParser(grammar, No.parsesLexicalNonterminals));

    assert(error !is null && error.msg == "invalid ELL(1) grammar");
}

@("repetition body sees continuation and exit through nested option")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "_1 c");
        rule("_1", "_2 b");
        rule("_2", "a");
        repetition("_1");
        option("_2");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto repetition = analysis.ruleOf(grammar.nonterminals[1]);
    auto body = repetition.alternatives.front;

    assert(analysis.valid);
    assert(analysis.first(repetition.lhs.nonterminal)[4]);
    assert(analysis.first(repetition.lhs.nonterminal)[5]);
    assert(analysis.follow(repetition.lhs.nonterminal).bitsSet.equal([3]));
    assert(analysis.follow(body.rhs.front).bitsSet.equal([4]));
    assert(analysis.follow(body.rhs[1])[3]);
    assert(analysis.follow(body.rhs[1])[4]);
    assert(analysis.follow(body.rhs[1])[5]);
    assert(analysis.exitDirector(repetition.lhs.nonterminal).bitsSet.equal([3]));
}

@("direct named option retains the implicit exit decision")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A a");
        rule("A", "a");
        rule("A", "b");
        option("A");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto rule = analysis.ruleOf(grammar.nonterminals[1]);

    assert(!analysis.valid);
    assert(analysis.director(rule.alternatives.front).bitsSet.equal([3]));
    assert(analysis.director(rule.alternatives[1]).bitsSet.equal([4]));
    assert(analysis.exitDirector(grammar.nonterminals[1]).bitsSet.empty);
}

@("lexical boundary propagates separator follow through subtokens")
unittest
{
    TestHyperGrammarBuilder builder;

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
    assert(analysis.follow(grammar.nonterminals[1])[2]);
    assert(analysis.follow(grammar.nonterminals[2])[2]);
}

@("lexical tail remains greedy when followed by a predicate")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word a");
        rule("Word", "b _1 P");
        rule("_1", "Letter");
        rule("Letter", "a");
        rule("P");
        starred("Word");
        repetition("_1");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto repetition = grammar.nonterminals[2];

    assert(analysis.valid);
    assert(analysis.isLexicalTail(repetition));
    assert(analysis.exitDirector(repetition).bitsSet.equal([2]));
}

@("lexical subtokens cannot be called by syntax")
unittest
{
    TestHyperGrammarBuilder builder;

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
    TestHyperGrammarBuilder builder;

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
    TestHyperGrammarBuilder builder;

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
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word");
        rule("Word", "A a");
        rule("A", "a");
        starred("Word");
        option("A");
    }
    auto grammar = builder.grammar;
    auto analysis = new Analysis(grammar);
    auto nonterminal = grammar.nonterminals[2];

    assert(!analysis.valid);
    assert(analysis.isLexical(nonterminal));
    assert(!analysis.isLexicalTail(nonterminal));
}

@("lexical repetition retains its greedy exit decision")
unittest
{
    import std.typecons : Yes;

    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word a");
        rule("Word", "b _1");
        rule("_1", "Letter");
        rule("Letter", "a");
        starred("Word");
        repetition("_1");
    }
    auto grammar = builder.grammar;

    logger.clear;

    auto analysis = new Analysis(grammar);
    auto repetition = analysis.ruleOf(grammar.nonterminals[2]);

    assert(analysis.valid);
    assert(analysis.isLexicalTail(grammar.nonterminals[3]));
    assert(analysis.exitDirector(repetition.lhs.nonterminal).bitsSet.equal([2]));
    assert(!logger.entries.canFind!(entry => entry.level == Level.warn));
    const source = generatedParser(grammar, analysis);

    assert(source.canFind("S.Get = &S.Get3;"));
    assert(source.canFind("if (token == S.whitespace) advance();"));
    assert(source.canFind("S.Get = &S.Get2;"));
    assert(source.canFind("case 2: break iterations;"));
    assert(source.canFind("frames ~= RepetitionFrame(1, children, position);"));
    assert(!(new Analysis(grammar, Yes.parsesLexicalNonterminals)).valid);
}

@("nullable repetition reports the ELL1 conflict without generated left recursion")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word a");
        rule("Word", "b _1");
        rule("_1", "_2");
        rule("_2", "a");
        starred("Word");
        repetition("_1");
        option("_2");
    }
    auto grammar = builder.grammar;

    logger.clear;

    auto analysis = new Analysis(grammar);
    auto repetition = analysis.ruleOf(grammar.nonterminals[2]);

    assert(!analysis.valid);
    assert(analysis.director(repetition.alternatives.front).bitsSet.equal([3]));
    assert(analysis.exitDirector(repetition.lhs.nonterminal).bitsSet.empty);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
    assert(!logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("repetition detects explicit left recursion")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A b");
        rule("A", "A a");
        repetition("A");
    }
    logger.clear;

    assert(!(new Analysis(builder.grammar)).valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("priority and redundant operators produce distinct generated decisions")
unittest
{
    TestHyperGrammarBuilder builder;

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
        rule("_2", "a");
        rule("_3", "f");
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
    assert(analysis.director(start.alternatives[0]).bitsSet.equal([3]));
    assert(analysis.director(start.alternatives[1]).bitsSet.equal([9]));
    assert(analysis.director(start.alternatives[2]).bitsSet.equal([6]));
    assert(analysis.director(start.alternatives[3]).bitsSet.equal([7]));
    assert(analysis.director(start.alternatives[4]).bitsSet.equal([8]));
    assert(analysis.director(start.alternatives[5]).bitsSet.equal([10]));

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

    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "Word c");
        rule("Word", "b _1");
        rule("_1", "Letter");
        rule("Letter", "a");
        starred("Word");
        repetition("_1");
    }
    auto grammar = builder.grammar;
    auto analysis = generateParser(grammar, Yes.parsesLexicalNonterminals);
    auto repetition = analysis.ruleOf(grammar.nonterminals[2]);

    assert(analysis.valid);
    assert(!analysis.isLexical(grammar.nonterminals[1]));
    assert(analysis.exitDirector(repetition.lhs.nonterminal).bitsSet.equal([3]));

    const source = generatedParser(grammar, analysis);

    assert(!source.canFind("S.Get = &S.Get3;"));
    assert(source.canFind("case 3: break iterations;"));
}

@("original EBNF operators retain their bodies and implicit exits")
unittest
{
    import gamma.grammar.hyper.Group : Group;
    import gamma.grammar.hyper.Option : Option;
    import gamma.grammar.hyper.Repetition : Repetition;
    import gamma.input.epsilang.fixture : fixture;
    import std.typecons : No;

    auto input = fixture;

    input.parse("S <+'ok': result>: A 'c'. A: { ['a'] ('b' | 'd') }. result = 'ok'.").pass;

    auto hyper = input.hyperGrammar;
    auto plain = hyper.plainHyperGrammar;
    auto analysis = new Analysis(hyper.grammar, No.parsesLexicalNonterminals, plain.grammar);
    auto named = hyper.nonterminals[1];
    auto repetition = cast(Repetition) analysis.operatorOf(named);

    assert(plain.plainHyperGrammar is plain);
    assert(hyper.plainHyperGrammar is plain);
    assert(analysis.valid);
    assert(repetition !is null);
    assert(analysis.ruleOf(named) is repetition.rule);
    assert(repetition.rule.alternatives.front.rhs.length == 2);
    assert(cast(Option) repetition.rule.alternatives.front.rhs[0]);
    assert(cast(Group) repetition.rule.alternatives.front.rhs[1]);
    assert(!analysis.isAnonymous(named));
    assert(!analysis.isGenerated(repetition.rule.lhs.nonterminal));
    assert(analysis.director(repetition.rule.alternatives.front).count == 3);
    assert(analysis.exitDirector(named).count == 1);
}

@("abandoned nonterminal has no generated parser")
unittest
{
    TestHyperGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a");
        nonterminal("_1");
    }
    auto grammar = builder.grammar;
    auto abandoned = grammar.nonterminals[1];
    auto analysis = new Analysis(grammar);

    assert(grammar.ruleOf(abandoned) is null);
    assert(analysis.valid);
    assert(!analysis.isGenerated(abandoned));
    assert(analysis.exitDirector(abandoned).bitsSet.empty);
}

@("calls to nonproductive nonterminals generate a runtime error")
unittest
{
    TestHyperGrammarBuilder builder;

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
    assert(!analysis.isGenerated(grammar.nonterminals[1]));
    assert(analysis.director(grammar.rules.front.alternatives[1]).bitsSet.equal([4, 5]));

    const source = generatedParser(grammar, analysis);

    assert(source.canFind(`throw new Exception("runtime error: call of nonproductive nonterminal!");`));
    assert(!source.canFind("SyntaxTreeNode parse1()"));
}

@("generated rule nodes preserve child order and alternative numbers")
unittest
{
    import std.string : indexOf;

    TestHyperGrammarBuilder builder;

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

/**
 * Returns generated parser source without compiling or running the compiler.
 */
private string generatedParser(Grammar grammar, Analysis analysis)
{
    import gamma.parsgen.ell1.CodeGenerator : generateCode;
    import std.file : mkdir, readText, rmdirRecurse, tempDir;
    import std.path : buildPath;
    import std.uuid : randomUUID;

    const directory = buildPath(tempDir, randomUUID.toString);

    mkdir(directory);
    scope (exit)
        rmdirRecurse(directory);

    return readText(generateCode(grammar, analysis, directory, 0).front);
}
