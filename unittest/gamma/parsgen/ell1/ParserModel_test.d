module gamma.parsgen.ell1.ParserModel_test;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.EBNFConverter : convert;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.grammar.TestGrammarBuilder : symbol;
import gamma.parsgen.ell1.ParserModel;
import log : Level, logger;
import std.algorithm : canFind, count, equal;
import std.range : empty, front;

@("nullable prefix and follow sets determine director sets")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A b");
            rule("A", "a");
            rule("A");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);
    auto rule = parserModel.ruleOf(grammar.nonterminals[1]);

    assert(parserModel.valid);
    assert(parserModel.firstSet(grammar.startSymbol)[3]);
    assert(parserModel.firstSet(grammar.startSymbol)[4]);
    assert(parserModel.followSet(rule.lhs.nonterminal).bitsSet.equal([3]));
    assert(parserModel.directorSet(rule.alternatives[1]).bitsSet.equal([3]));
    auto startAlternative = grammar.ruleOf(grammar.startSymbol).alternatives[0];
    assert(parserModel.followSet(startAlternative.rhs[0]).bitsSet.equal([3]));
    assert(parserModel.followSet(startAlternative.rhs[1]).bitsSet.equal([0]));
}

@("FIRST includes every dependency in a nullable prefix")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A B C");
            rule("A", "a");
            rule("A");
            rule("B", "b");
            rule("B");
            rule("C", "D");
            rule("D", "c");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);

    assert(parserModel.valid);
    assert(parserModel.firstSet(grammar.startSymbol).bitsSet.equal([3, 4, 5]));
}

@("earlier alternatives retain overlapping lookahead and warn once")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a x");
            rule("S", "Choice y");
            rule("Choice", "a");
            rule("Choice", "b");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar);
    auto rule = grammar.ruleOf(grammar.startSymbol);

    assert(parserModel.valid);
    assert(parserModel.directorSet(rule.alternatives.front).bitsSet.equal([3]));
    assert(parserModel.directorSet(rule.alternatives[1]).bitsSet.equal([6]));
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

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Choice Tail");
            foreach (index; 0 .. choiceCount)
                rule("Choice", format!"t%c%c"(cast(char)('a' + index / 26), cast(char)('a' + index % 26)));
            rule("Tail", "z");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);
    auto choice = parserModel.ruleOf(grammar.nonterminals[1]);
    auto start = grammar.rules.front.alternatives.front;
    auto recovery = new Recovery(grammar, parserModel);
    const lastChoiceToken = firstUserToken + choiceCount - 1;
    const tailToken = lastChoiceToken + 1;
    auto firstSet = parserModel.firstSet(grammar.startSymbol);
    auto synchronization = recovery.synchronization(start.rhs.front);

    assert(parserModel.valid);
    assert(firstSet.length == tailToken + 1);
    assert(firstSet.count == choiceCount);
    assert(firstSet[firstUserToken] && firstSet[lastChoiceToken]);
    assert(parserModel.followSet(choice.lhs.nonterminal).bitsSet.equal([tailToken]));
    assert(parserModel.directorSet(choice.alternatives[$ - 1]).bitsSet.equal([lastChoiceToken]));
    assert(synchronization[tailToken]);

    firstSet[lastChoiceToken] = false;
    synchronization[tailToken] = false;

    assert(parserModel.firstSet(grammar.startSymbol)[lastChoiceToken]);
    assert(recovery.synchronization(start.rhs.front)[tailToken]);
}

@("complete shadowing invalidates the grammar")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a");
            rule("S", "a b");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);

    assert(!parserModel.valid);
}

@("left recursion through nullable prefix invalidates the grammar")
unittest
{
    import std.exception : collectException;
    import std.typecons : No;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "P S a");
            rule("S", "b");
            rule("P");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar);

    assert(parserModel.isPredicate(grammar.symbol("P")));
    assert(!parserModel.isPredicate(grammar.startSymbol));
    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));

    const error = collectException(generateParser(grammar, grammar, No.parsesLexicalNonterminals));

    assert(error !is null && error.msg == "invalid ELL(1) grammar");
}

@("left recursion reports the full component and preserves FIRST sets")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A");
            rule("A", "B");
            rule("A", "a");
            rule("B", "A");
            rule("B", "C");
            rule("B", "b");
            rule("C", "B");
            rule("C", "c");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar);

    assert(!parserModel.valid);
    assert(logger.entries.count!(entry => entry.message.canFind("left recursion")) == 1);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion over nonterminals: A, B, C")));
    foreach (nonterminal; grammar.nonterminals)
        assert(parserModel.firstSet(nonterminal).bitsSet.equal([3, 4, 5]));
}

@("FOLLOW propagates through a cycle of nullable suffixes")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A x");
            rule("S", "B y");
            rule("A", "a B");
            rule("A", "c");
            rule("B", "b A");
            rule("B", "d");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);
    auto a = grammar.nonterminals[1];
    auto b = grammar.nonterminals[2];

    assert(parserModel.valid);
    assert(parserModel.followSet(a).bitsSet.equal([3, 4]));
    assert(parserModel.followSet(b).bitsSet.equal([3, 4]));
    assert(parserModel.followSet(parserModel.ruleOf(a).alternatives.front.rhs[1]).bitsSet.equal([3, 4]));
    assert(parserModel.followSet(parserModel.ruleOf(b).alternatives.front.rhs[1]).bitsSet.equal([3, 4]));
}

@("repetition body sees continuation and exit through nested option")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "_1 c");
            rule("_1", "_2 b");
            rule("_2", "a");
            repetition("_1");
            option("_2");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto repetition = parserModel.ruleOf(grammar.nonterminals[1]);
    auto body = repetition.alternatives.front;

    assert(parserModel.valid);
    assert(parserModel.firstSet(repetition.lhs.nonterminal)[4]);
    assert(parserModel.firstSet(repetition.lhs.nonterminal)[5]);
    assert(parserModel.followSet(repetition.lhs.nonterminal).bitsSet.equal([3]));
    assert(parserModel.followSet(body.rhs.front).bitsSet.equal([4]));
    assert(parserModel.followSet(body.rhs[1])[3]);
    assert(parserModel.followSet(body.rhs[1])[4]);
    assert(parserModel.followSet(body.rhs[1])[5]);
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.equal([3]));
}

@("direct named option retains the implicit exit decision")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A a");
            rule("A", "a");
            rule("A", "b");
            option("A");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto rule = parserModel.ruleOf(grammar.nonterminals[1]);

    assert(!parserModel.valid);
    assert(parserModel.directorSet(rule.alternatives.front).bitsSet.equal([3]));
    assert(parserModel.directorSet(rule.alternatives[1]).bitsSet.equal([4]));
    assert(parserModel.exitSet(grammar.nonterminals[1]).bitsSet.empty);
}

@("lexical boundary propagates separator follow through subtokens")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word stop");
            rule("Word", "Letter");
            rule("Letter", "a");
            starred("Word");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);

    assert(parserModel.valid);
    assert(parserModel.followSet(grammar.nonterminals[1])[2]);
    assert(parserModel.followSet(grammar.nonterminals[2])[2]);
}

@("lexical tail remains greedy when followed by a predicate")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word a");
            rule("Word", "b _1 P");
            rule("_1", "Letter");
            rule("Letter", "a");
            rule("P");
            starred("Word");
            repetition("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto repetition = grammar.nonterminals[2];

    assert(parserModel.valid);
    assert(parserModel.isLexicalTail(repetition));
    assert(parserModel.exitSet(repetition).bitsSet.equal([2]));
}

@("lexical subtokens cannot be called by syntax")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word Letter");
            rule("Word", "Letter");
            rule("Letter", "a");
            starred("Word");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    assert(!(new ParserModel(grammar, grammar)).valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("calls sub-token")));
}

@("nullable starred token invalidates grammar")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word b");
            rule("Word", "a");
            rule("Word");
            starred("Word");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    assert(!(new ParserModel(grammar, grammar)).valid);
}

@("starred start symbol invalidates grammar")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a");
            starred("S");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    assert(!(new ParserModel(grammar, grammar)).valid);
}

@("an option in a non-tail lexical call has no conflict exemption")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word");
            rule("Word", "A a");
            rule("A", "a");
            starred("Word");
            option("A");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto nonterminal = grammar.nonterminals[2];

    assert(!parserModel.valid);
    assert(parserModel.isLexical(nonterminal));
    assert(!parserModel.isLexicalTail(nonterminal));
}

@("lexical repetition retains its greedy exit decision")
unittest
{
    import std.typecons : Yes;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word a");
            rule("Word", "b _1");
            rule("_1", "Letter");
            rule("Letter", "a");
            starred("Word");
            repetition("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto plainGrammar = grammar.convert;

    logger.clear;

    auto parserModel = new ParserModel(grammar, plainGrammar);
    auto repetition = parserModel.ruleOf(grammar.nonterminals[2]);

    assert(parserModel.valid);
    assert(parserModel.isLexicalTail(grammar.nonterminals[3]));
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.equal([2]));
    assert(!logger.entries.canFind!(entry => entry.level == Level.warn));
    const source = generatedParser(grammar, parserModel);

    assert(source.canFind("S.Get = &S.Get3;"));
    assert(source.canFind("if (token == S.whitespace) advance();"));
    assert(source.canFind("S.Get = &S.Get2;"));
    assert(source.canFind("case 2: break iterations;"));
    assert(source.canFind("frames ~= RepetitionFrame(1, children, position);"));
    assert(!(new ParserModel(grammar, plainGrammar, Yes.parsesLexicalNonterminals)).valid);
}

@("nullable repetition reports the ELL1 conflict without generated left recursion")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word a");
            rule("Word", "b _1");
            rule("_1", "_2");
            rule("_2", "a");
            starred("Word");
            repetition("_1");
            option("_2");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto repetition = parserModel.ruleOf(grammar.nonterminals[2]);

    assert(!parserModel.valid);
    assert(parserModel.directorSet(repetition.alternatives.front).bitsSet.equal([3]));
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.empty);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
    assert(!logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("repetition detects explicit left recursion")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A b");
            rule("A", "A a");
            repetition("A");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    assert(!(new ParserModel(grammar, grammar.convert)).valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("alternative priority determines generated decisions")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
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

            return grammar;
        }
    }

    auto grammar = testGrammar;

    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto start = grammar.ruleOf(grammar.startSymbol);

    assert(parserModel.valid);
    assert(parserModel.directorSet(start.alternatives[0]).bitsSet.equal([3]));
    assert(parserModel.directorSet(start.alternatives[1]).bitsSet.equal([9]));
    assert(parserModel.directorSet(start.alternatives[2]).bitsSet.equal([6]));
    assert(parserModel.directorSet(start.alternatives[3]).bitsSet.equal([7]));
    assert(parserModel.directorSet(start.alternatives[4]).bitsSet.equal([8]));
    assert(parserModel.directorSet(start.alternatives[5]).bitsSet.equal([10]));

    const source = generatedParser(grammar, parserModel);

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

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word c");
            rule("Word", "b _1");
            rule("_1", "Letter");
            rule("Letter", "a");
            starred("Word");
            repetition("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = generateParser(grammar, grammar.convert, Yes.parsesLexicalNonterminals);
    auto repetition = parserModel.ruleOf(grammar.nonterminals[2]);

    assert(parserModel.valid);
    assert(!parserModel.isLexical(grammar.nonterminals[1]));
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.equal([3]));

    const source = generatedParser(grammar, parserModel);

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

    auto input = fixture;

    input.parse("S <+'ok': result>: A 'c'. A: { ['a'] ('b' | 'd') }. result = 'ok'.").pass;

    auto hyper = input.hyperGrammar;
    auto plain = hyper.plainHyperGrammar;
    auto parserModel = new ParserModel(hyper.grammar, plain.grammar);
    auto named = hyper.nonterminals[1];
    auto repetition = cast(Repetition) parserModel.operatorOf(named);

    assert(plain.plainHyperGrammar is plain);
    assert(hyper.plainHyperGrammar is plain);
    assert(parserModel.valid);
    assert(repetition !is null);
    assert(parserModel.ruleOf(named) is repetition.rule);
    assert(repetition.rule.alternatives.front.rhs.length == 2);
    assert(cast(Option) repetition.rule.alternatives.front.rhs[0]);
    assert(cast(Group) repetition.rule.alternatives.front.rhs[1]);
    assert(!parserModel.isAnonymous(named));
    assert(parserModel.ruleOf(repetition.rule.lhs.nonterminal) is null);
    assert(parserModel.directorSet(repetition.rule.alternatives.front).count == 3);
    assert(parserModel.exitSet(named).count == 1);
}

@("abandoned nonterminal has no generated parser")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a");
            nonterminal("_1");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto abandoned = grammar.nonterminals[1];
    auto parserModel = new ParserModel(grammar, grammar);

    assert(grammar.ruleOf(abandoned) is null);
    assert(parserModel.valid);
    assert(parserModel.isUseless(abandoned));
    assert(parserModel.exitSet(abandoned).bitsSet.empty);
}

@("calls to nonproductive nonterminals generate a runtime error")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "a");
            rule("S", "Dead");
            rule("Dead", "b Dead");
            rule("Dead", "c Dead");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);

    assert(parserModel.valid);
    assert(!parserModel.isUseless(grammar.startSymbol));
    assert(parserModel.isUseless(grammar.nonterminals[1]));
    assert(parserModel.directorSet(grammar.rules.front.alternatives[1]).bitsSet.equal([4, 5]));

    const source = generatedParser(grammar, parserModel);

    assert(source.canFind(`throw new Exception("runtime error: call of nonproductive nonterminal!");`));
    assert(!source.canFind("SyntaxTreeNode parse1()"));
}

@("generated rule nodes preserve child order and alternative numbers")
unittest
{
    import std.string : indexOf;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Value Value");
            rule("Value", "a");
            rule("Value", "b");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar);
    const source = generatedParser(grammar, parserModel);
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
private string generatedParser(Grammar grammar, ParserModel parserModel)
{
    import gamma.parsgen.ell1.CodeGenerator : generateCode;
    import std.file : mkdir, readText, rmdirRecurse, tempDir;
    import std.path : buildPath;
    import std.uuid : randomUUID;

    const directory = buildPath(tempDir, randomUUID.toString);

    mkdir(directory);
    scope (exit)
        rmdirRecurse(directory);

    return readText(generateCode(grammar, parserModel, directory, 0).front);
}
