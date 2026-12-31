module gamma.parsgen.ell1.ParserModel_test;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.EBNFConverter : convert;
import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
import gamma.grammar.TestGrammarBuilder : symbol;
import gamma.lexgen.Token : endToken, firstUserToken, separatorToken;
import gamma.parsgen.ell1.ParserModel : generateParser, ParserModel;
import log : logger;
import std.algorithm : canFind, equal;
import std.range : empty, front;
import std.typecons : No, Yes;

@("nullable prefix and follow sets determine director sets")
unittest
{
    // S: A 'b'.
    // A: 'a' | .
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

    assert(grammar.terminalForToken(3).toString == "'b'");
    assert(grammar.terminalForToken(4).toString == "'a'");
    assert(parserModel.valid);
    assert(parserModel.firstSet(grammar.startSymbol).bitsSet.equal([3, 4]));
    assert(parserModel.followSet(rule.lhs.nonterminal).bitsSet.equal([3]));
    assert(parserModel.directorSet(rule.alternatives[1]).bitsSet.equal([3]));

    auto startAlternative = grammar.ruleOf(grammar.startSymbol).alternatives[0];

    assert(parserModel.followSet(startAlternative.rhs[0]).bitsSet.equal([3]));
    assert(parserModel.followSet(startAlternative.rhs[1]).bitsSet.equal([endToken]));
}

@("FIRST includes every dependency in a nullable prefix")
unittest
{
    // S: A B C.
    // A: 'a' | .
    // B: 'b' | .
    // C: D.
    // D: 'c'.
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

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(grammar.terminalForToken(5).toString == "'c'");
    assert(parserModel.valid);
    assert(parserModel.firstSet(grammar.startSymbol).bitsSet.equal([3, 4, 5]));
}

@("earlier alternatives retain overlapping lookahead and warn")
unittest
{
    // S: 'a' 'x' | Choice 'y'.
    // Choice: 'a' | 'b'.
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

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(grammar.terminalForToken(6).toString == "'b'");
    assert(parserModel.valid);
    assert(parserModel.directorSet(rule.alternatives[0]).bitsSet.equal([3]));
    assert(parserModel.directorSet(rule.alternatives[1]).bitsSet.equal([6]));
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative partially shadowed")));
}

@("complete shadowing invalidates the grammar")
unittest
{
    // S: 'a' | 'a' 'b'.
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

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar);

    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
}

@("left recursion through nullable prefix invalidates the grammar")
unittest
{
    import std.exception : collectException;

    // S: P S 'a' | 'b'.
    // P: .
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

    assert(parserModel.properties.isPredicate(grammar.symbol("P")));
    assert(!parserModel.properties.isPredicate(grammar.startSymbol));
    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));

    const error = collectException(generateParser(grammar, grammar, No.parsesLexicalNonterminals));

    assert(error !is null && error.msg == "invalid ELL(1) grammar");
}

@("left recursion reports the full component and preserves FIRST sets")
unittest
{
    // S: A.
    // A: B | 'a'.
    // B: A | C | 'b'.
    // C: B | 'c'.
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

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(grammar.terminalForToken(5).toString == "'c'");
    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion over nonterminals: A, B, C")));
    foreach (nonterminal; grammar.nonterminals)
        assert(parserModel.firstSet(nonterminal).bitsSet.equal([3, 4, 5]));
}

@("FOLLOW propagates through mutual right recursion")
unittest
{
    // S: A 'x' | B 'y'.
    // A: 'a' B | 'c'.
    // B: 'b' A | 'd'.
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

    assert(grammar.terminalForToken(3).toString == "'x'");
    assert(grammar.terminalForToken(4).toString == "'y'");
    assert(parserModel.valid);
    assert(parserModel.followSet(grammar.nonterminals[1]).bitsSet.equal([3, 4]));
    assert(parserModel.followSet(grammar.nonterminals[2]).bitsSet.equal([3, 4]));
    assert(parserModel.followSet(parserModel.ruleOf(grammar.nonterminals[1]).alternatives.front.rhs[1]).bitsSet
            .equal([3, 4]));
    assert(parserModel.followSet(parserModel.ruleOf(grammar.nonterminals[2]).alternatives.front.rhs[1]).bitsSet
            .equal([3, 4]));
}

@("repetition body sees continuation and exit through nested option")
unittest
{
    // S: {['a'] 'b'} 'c'.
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

    assert(grammar.terminalForToken(3).toString == "'c'");
    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(grammar.terminalForToken(5).toString == "'a'");
    assert(parserModel.valid);
    assert(parserModel.firstSet(repetition.lhs.nonterminal).bitsSet.equal([4, 5]));
    assert(parserModel.followSet(repetition.lhs.nonterminal).bitsSet.equal([3]));
    assert(parserModel.followSet(body.rhs[0]).bitsSet.equal([4]));
    assert(parserModel.followSet(body.rhs[1]).bitsSet.equal([3, 4, 5]));
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.equal([3]));
}

@("direct named option retains the implicit exit decision")
unittest
{
    // S: A 'a'.
    // A: ['a' | 'b'].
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

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto rule = parserModel.ruleOf(grammar.nonterminals[1]);

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(!parserModel.valid);
    // The 'a' alternative claims the only lookahead for skipping A.
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
    assert(parserModel.directorSet(rule.alternatives[0]).bitsSet.equal([3]));
    assert(parserModel.directorSet(rule.alternatives[1]).bitsSet.equal([4]));
    assert(parserModel.exitSet(grammar.nonterminals[1]).bitsSet.empty);
}

@("lexical boundary propagates separator follow through subtokens")
unittest
{
    // S: Word 'stop'.
    // Word*: Letter.
    // Letter: 'a'.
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

    assert(grammar.terminalForToken(3).toString == "'stop'");
    assert(parserModel.valid);
    assert(parserModel.followSet(grammar.nonterminals[1]).bitsSet.equal([separatorToken, 3]));
    assert(parserModel.followSet(grammar.nonterminals[2]).bitsSet.equal([separatorToken, 3]));
}

@("lexical tail remains greedy when followed by a predicate")
unittest
{
    // S: Word 'a'.
    // Word*: 'b' {Letter} P.
    // Letter: 'a'.
    // P: .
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
    assert(parserModel.lexicalProperties.isLexicalTail(repetition));
    assert(parserModel.exitSet(repetition).bitsSet.equal([separatorToken]));
}

@("lexical subtokens cannot be called by syntax")
unittest
{
    // S: Word Letter.
    // Word*: Letter.
    // Letter: 'a'.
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

    auto parserModel = new ParserModel(grammar, grammar);

    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("nonterminal S calls sub-token Letter")));
}

@("nullable starred token invalidates grammar")
unittest
{
    // S: Word 'b'.
    // Word*: 'a' | .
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

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar);

    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("marked token Word is nullable")));
}

@("starred start symbol invalidates grammar")
unittest
{
    // S*: 'a'.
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

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar);

    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("start symbol must not be a token")));
}

@("an option in a non-tail lexical call has no conflict exception")
unittest
{
    // S: Word.
    // Word*: A 'a'.
    // A: B.
    // B: ['a'].
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "Word");
            rule("Word", "A a");
            rule("A", "B");
            rule("B", "a");
            starred("Word");
            option("B");

            return grammar;
        }
    }

    auto grammar = testGrammar;

    logger.clear;

    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto outer = grammar.nonterminals[2];
    auto option = grammar.nonterminals[3];

    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
    assert(parserModel.lexicalProperties.isLexical(outer) && parserModel.lexicalProperties.isLexical(option));
    assert(!parserModel.lexicalProperties.isLexicalTail(outer) && !parserModel.lexicalProperties.isLexicalTail(option));
}

static foreach (parsesLexicalNonterminals; [No.parsesLexicalNonterminals, Yes.parsesLexicalNonterminals])
{
    @((parsesLexicalNonterminals == Yes.parsesLexicalNonterminals)
            ? "repetition conflicts with the next letter when regular marks are ignored"
            : "lexical repetition retains its greedy exit decision")
    unittest
    {
        // S: Word 'a'.
        // Word*: 'b' {Letter}.
        // Letter: 'a'.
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

        logger.clear;

        auto parserModel = new ParserModel(grammar, grammar.convert, parsesLexicalNonterminals);

        static if (parsesLexicalNonterminals == Yes.parsesLexicalNonterminals)
        {
            assert(!parserModel.valid);
            assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
        }
        else
        {
            auto repetition = parserModel.ruleOf(grammar.nonterminals[2]);

            assert(parserModel.valid);
            assert(parserModel.lexicalProperties.isLexicalTail(grammar.nonterminals[3]));
            assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.equal([separatorToken]));
            assert(!logger.entries.canFind!(entry => entry.message.canFind("alternative partially shadowed")));
        }
    }
}

@("nullable repetition reports the ELL1 conflict without generated left recursion")
unittest
{
    // S: Word 'a'.
    // Word*: 'b' {['a']}.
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

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("alternative completely shadowed")));
    assert(!logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
    assert(parserModel.directorSet(repetition.alternatives.front).bitsSet.equal([3]));
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.empty);
}

@("repetition detects explicit left recursion")
unittest
{
    // S: A 'b'.
    // A: {A 'a'}.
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

    auto parserModel = new ParserModel(grammar, grammar.convert);

    assert(!parserModel.valid);
    assert(logger.entries.canFind!(entry => entry.message.canFind("left recursion")));
}

@("alternative priority determines director sets")
unittest
{
    // S: 'a' 'x' | Choice 'y' | (['a']) 'c' | {'a'} 'd' | 'e' | ['f'] 'e'.
    // Choice: 'a' | 'b'.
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

    assert(grammar.terminalForToken(3).toString == "'a'");
    assert(grammar.terminalForToken(6).toString == "'c'");
    assert(grammar.terminalForToken(7).toString == "'d'");
    assert(grammar.terminalForToken(8).toString == "'e'");
    assert(grammar.terminalForToken(9).toString == "'b'");
    assert(grammar.terminalForToken(10).toString == "'f'");
    assert(parserModel.valid);
    assert(parserModel.directorSet(start.alternatives[0]).bitsSet.equal([3]));
    assert(parserModel.directorSet(start.alternatives[1]).bitsSet.equal([9]));
    assert(parserModel.directorSet(start.alternatives[2]).bitsSet.equal([6]));
    assert(parserModel.directorSet(start.alternatives[3]).bitsSet.equal([7]));
    assert(parserModel.directorSet(start.alternatives[4]).bitsSet.equal([8]));
    assert(parserModel.directorSet(start.alternatives[5]).bitsSet.equal([10]));
}

@("ignoring regular marks accepts an unambiguous repetition without separator lookahead")
unittest
{
    // S: Word 'c'.
    // Word*: 'b' {Letter}.
    // Letter: 'a'.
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

    assert(grammar.terminalForToken(3).toString == "'c'");
    assert(parserModel.valid);
    assert(!parserModel.lexicalProperties.isLexical(grammar.nonterminals[1]));
    assert(parserModel.exitSet(repetition.lhs.nonterminal).bitsSet.equal([3]));
}

@("original EBNF operators retain their bodies and implicit exits")
unittest
{
    import gamma.grammar.hyper.Group : Group;
    import gamma.grammar.hyper.Option : Option;
    import gamma.grammar.hyper.Repetition : Repetition;

    // S: A 'c'.
    // A: {['a'] ('b' | 'd')}.
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("S", "A c");
            rule("A", "_1 _2");
            rule("_1", "a");
            rule("_2", "b");
            rule("_2", "d");
            repetition("A");
            option("_1");
            group("_2");

            return grammar;
        }
    }

    auto grammar = testGrammar;
    auto parserModel = new ParserModel(grammar, grammar.convert);
    auto repetitionNonterminal = grammar.nonterminals[1];
    auto repetition = cast(Repetition) parserModel.operatorOf(repetitionNonterminal);

    assert(parserModel.valid);
    assert(repetition !is null);
    assert(parserModel.ruleOf(repetitionNonterminal) is repetition.rule);
    assert(repetition.rule.alternatives.front.rhs.length == 2);
    assert(cast(Option) repetition.rule.alternatives.front.rhs[0]);
    assert(cast(Group) repetition.rule.alternatives.front.rhs[1]);
    assert(!parserModel.isAnonymous(repetitionNonterminal));
    assert(parserModel.ruleOf(repetition.rule.lhs.nonterminal) is null);

    assert(grammar.terminalForToken(3).toString == "'c'");
    assert(grammar.terminalForToken(4).toString == "'a'");
    assert(grammar.terminalForToken(5).toString == "'b'");
    assert(grammar.terminalForToken(6).toString == "'d'");
    assert(parserModel.directorSet(repetition.rule.alternatives.front).bitsSet.equal([4, 5, 6]));
    assert(parserModel.exitSet(repetitionNonterminal).bitsSet.equal([3]));
}

@("abandoned nonterminal has no generated parser")
unittest
{
    // S: 'a'.
    // But nonterminal _1 wiha no rule.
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
    assert(parserModel.properties.isUseless(abandoned));
    assert(parserModel.exitSet(abandoned).bitsSet.empty);
}

@("not productive nonterminal retains lookahead but is useless")
unittest
{
    // S: 'a' | Dead.
    // Dead: 'b' Dead | 'c' Dead.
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

    assert(grammar.terminalForToken(4).toString == "'b'");
    assert(grammar.terminalForToken(5).toString == "'c'");
    assert(parserModel.valid);
    assert(!parserModel.properties.isUseless(grammar.startSymbol));
    assert(parserModel.properties.isUseless(grammar.nonterminals[1]));
    assert(parserModel.directorSet(grammar.rules.front.alternatives[1]).bitsSet.equal([4, 5]));
}

/**
 * Returns the grammar terminal corresponding to a user token number.
 */
private auto terminalForToken(Grammar grammar, size_t tokenNumber)
{
    return grammar.terminal(tokenNumber - firstUserToken);
}
