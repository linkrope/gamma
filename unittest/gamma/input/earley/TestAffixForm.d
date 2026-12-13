module gamma.input.earley.TestAffixForm;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.TestGrammarBuilder : GrammarBuilderException, symbol, TestGrammarLexer, Token;
import gamma.grammar.affixes.Variable : Variable;
import gamma.input.earley.AffixForm : AffixForm;
import std.range : drop, empty;
import std.string : lineSplitter;

/// Builds an affix form using test grammar names and optionally numbered or unequal variables.
AffixForm affixForm(Grammar grammar, string line)
in (line.lineSplitter.drop(1).empty)
{
    import std.exception : enforce;
    import std.format : format;
    import std.typecons : Nullable;

    auto lexer = TestGrammarLexer(line);
    SymbolNode[] symbolNodes = null;
    Variable[] variables = null;

    string diagnostic(string reason)
    {
        return format!"affix form: %s\n%s"(reason, lexer.position);
    }

    while (!lexer.empty)
    {
        const position = lexer.position;

        if (lexer.front.isTerminal)
        {
            symbolNodes ~= new SymbolNode(grammar.symbol(lexer.front.text), position);
            lexer.popFront;
        }
        else if (lexer.front.text == "!" || lexer.front.isNonterminal)
        {
            const unequal = lexer.front.text == "!";

            if (unequal)
                lexer.popFront;

            enforce!GrammarBuilderException(lexer.front.isNonterminal,
                diagnostic("expected variable after '!'"));

            const token = lexer.front;
            auto nonterminal = cast(Nonterminal) grammar.symbol(token.text);

            assert(nonterminal !is null);

            symbolNodes ~= new SymbolNode(nonterminal, lexer.position);
            lexer.popFront;

            Nullable!string number;

            if (lexer.front.kind == Token.Kind.number)
            {
                number = lexer.front.text;
                lexer.popFront;
            }
            variables ~= new Variable(unequal, nonterminal, number, position);
        }
        else
        {
            const reason = format!"expected terminal or variable, but got '%s'"(lexer.front.text);

            throw new GrammarBuilderException(diagnostic(reason));
        }
    }
    return new AffixForm(symbolNodes, variables, lexer.position);
}

@("reject missing variable after unequal")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    const error = collectException!GrammarBuilderException(testGrammar.affixForm("!"));

    assert(error !is null && error.msg.canFind("expected variable after '!'"));
}

@("report unexpected token in affix form")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    const error = collectException!GrammarBuilderException(testGrammar.affixForm("?"));

    assert(error !is null && error.msg.canFind("expected terminal or variable, but got '?'"));
}

version (unittest) private auto testGrammar()
{
    import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;

    with (TestGrammarBuilder())
    {
        rule("S", "a");

        return grammar;
    }
}
