/**
 * Test grammar notation shared by TestGrammarBuilder and TestHyperGrammarBuilder.
 *
 * Collect declarations in any order; grammar constructs the result.
 * Each rule takes a left side and an optional right side for one alternative.
 * Omit the right side for an empty alternative. The first rule supplies the start symbol.
 * Nonterminal names contain Unicode letters and start with an uppercase letter. Anonymous
 * nonterminals use _ followed by Unicode numeric characters. Other names starting with a Unicode letter
 * are terminals and are stored
 * in single quotes. Declare additional nonterminals with nonterminal and starred
 * nonterminals with lexical. Nonterminals may have no rules. Duplicate alternatives
 * are retained, and whitespace is allowed between tokens.
 *
 * Use TestHyperGrammarBuilder for affixes. Declare each parameterized
 * nonterminal once with signature, using + for output and - for input domains.
 * Omit brackets for zero parameters. Variables are domain names with optional
 * numeric suffixes and ! for inequality. Composite terms name their domain and
 * alternative, with children in parentheses when present, for example
 * Tree.add(Tree1, Tree.leaf). Each nested composite names its domain. The meta
 * alternatives are inferred; inconsistent child domains or arities are rejected.
 *
 * ---
 * with (TestHyperGrammarBuilder())
 * {
 *     signature("Start", "<+ Tree>");
 *     lexical("Word");
 *     rule("Start<Tree.leaf>", "Word");
 *     rule("Word", "letter");
 *     auto built = hyperGrammar;
 * }
 * ---
 *
 * The hyper builder also provides hyperGrammar and metaGrammar factories.
 * Its grammar view retains hyper nodes; consumers
 * requiring plain nodes need an explicit projection. Invalid setup raises
 * GrammarBuilderException. For lowering comparisons, use CanonicalGrammar's
 * assertEqual with the real lowered grammar and an independent expected fixture;
 * see EBNFConverter_test for examples.
 */
module gamma.grammar.TestGrammarBuilder;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarBuilder : GrammarBuilder;
import gamma.grammar.Nonterminal : Nonterminal;
import io : Input;
import std.exception : enforce;
import std.range : empty;

/// A malformed test fixture, as distinct from a failure in the system under test.
class GrammarBuilderException : Exception
{
    this(string message, string file = __FILE__, size_t line = __LINE__)
    {
        super("Grammar fixture setup: " ~ message, file, line);
    }
}

struct RuleText
{
    string lhs;
    string rhs;
}

/// Collects one plain grammar alternative per rule call.
struct TestGrammarBuilder
{
    private RuleText[] rules;
    private string[] lexicalNames;
    private string[] nonterminalNames;

    void rule(string lhs, string rhs = "")
    {
        this.rules ~= RuleText(lhs, rhs);
    }

    void lexical(string name)
    {
        this.lexicalNames ~= name;
    }

    void nonterminal(string name)
    {
        enforce!GrammarBuilderException(name.isNonterminalName, "invalid nonterminal declaration '" ~ name ~ "'");

        this.nonterminalNames ~= name;
    }

    Grammar grammar()
    {
        enforce!GrammarBuilderException(!this.rules.empty, "no rules were supplied");

        GrammarBuilder builder;
        Nonterminal start;
        foreach (ruleIndex, text; this.rules)
            addRule(builder, text, ruleIndex + 1, start);
        foreach (name; this.nonterminalNames)
            builder.buildNonterminal(name);

        builder.markStarredNonterminals(this.lexicalNames);
        return builder.buildGrammar(start);
    }
}

/// Finds a grammar symbol by its notation name.
auto symbol(Grammar grammar, string name)
{
    import gamma.grammar.Symbol : Symbol;

    foreach (nonterminal; grammar.nonterminals)
        if (nonterminal.toString == name)
            return cast(Symbol) nonterminal;
    foreach (terminal; grammar.terminals)
        if (terminal.toString == name.terminalRepresentation)
            return cast(Symbol) terminal;
    throw new GrammarBuilderException("unknown grammar symbol '" ~ name ~ "'");
}

/// Quotes terminal text produced by the test grammar notation.
package(gamma.grammar) string terminalRepresentation(string text)
{
    import std.format : format;

    return format!"'%s'"(text);
}

private void addRule(ref GrammarBuilder builder, RuleText text, size_t ruleNumber, ref Nonterminal start)
{
    import gamma.grammar.Alternative : Alternative;
    import gamma.grammar.LhsNode : LhsNode;
    import gamma.grammar.Node : Node;
    import gamma.grammar.SymbolNode : SymbolNode;
    import gamma.util.Position : Position;
    import std.format : format;

    auto parser = GrammarNotationParser(text.lhs, format!"rule %s left-hand side"(ruleNumber));
    const lhsToken = parser.expectName;

    parser.lexer.popFront;

    if (!lhsToken.isNonterminal)
        parser.fail("expected a nonterminal on the left-hand side");

    parser.finish;

    auto lhs = builder.buildNonterminal(lhsToken.text);

    if (start is null)
        start = lhs;
    parser = GrammarNotationParser(text.rhs, format!"rule %s right-hand side"(ruleNumber));

    Node[] rhs;

    while (!parser.lexer.empty)
    {
        const token = parser.expectName;

        parser.lexer.popFront;
        if (token.isNonterminal)
            rhs ~= new SymbolNode(builder.buildNonterminal(token.text), Position.init);
        else
            rhs ~= new SymbolNode(builder.buildTerminal(token.text.terminalRepresentation), Position.init);
    }
    builder.add(new Alternative(new LhsNode(lhs, Position.init), rhs, Position.init));
}

package(gamma.grammar) void markStarredNonterminals(ref GrammarBuilder builder, string[] lexicalNames)
{
    import std.format : format;

    bool[string] seen = null;

    foreach (name; lexicalNames)
    {
        enforce!GrammarBuilderException(name.isNonterminalName && name !in seen,
            format!"invalid or repeated lexical declaration '%s'"(name));

        auto nonterminal = builder.nonterminalMap.get(name, null);

        enforce!GrammarBuilderException(nonterminal !is null,
            format!"undefined lexical nonterminal '%s'"(name));

        seen[name] = true;
        builder.star(nonterminal);
    }
}

@("lexical declarations can precede rules")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            lexical("Word");
            rule("Start", "Word");
            rule("Word", "letter");

            return grammar;
        }
    }

    with (testGrammar)
    {
        assert(starredNonterminals.length == 1);
        assert(nonterminals[1] in starredNonterminals);
    }
}

@("fixture syntax errors identify their rule and position")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    with (TestGrammarBuilder())
    {
        rule("Start", "token | other");

        auto error = collectException!GrammarBuilderException(grammar);

        assert(error !is null);
        assert(error.msg.canFind("rule 1 right-hand side\nstring:1:7"));
        assert(error.msg.canFind("token | other"));
    }
}

@("nonterminals without rules are retained")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("Start", "Missing");
            nonterminal("Unused");

            return grammar;
        }
    }

    with (testGrammar)
    {
        assert(nonterminals.length == 3);
        assert(ruleOf(nonterminals[1]) is null);
        assert(ruleOf(nonterminals[2]) is null);
    }
}

package(gamma) struct Token
{
    enum Kind
    {
        other,
        terminal,
        nonterminal,
        anonymous,
        number,
    }

    Kind kind;
    string text;

    bool isTerminal() const
    {
        return this.kind == Kind.terminal;
    }

    bool isNonterminal() const
    {
        return this.kind == Kind.nonterminal || this.kind == Kind.anonymous;
    }
}

package(gamma) struct TestGrammarLexer
{
    private string text;
    private Input input;
    private Input tokenStart;
    private Token token;

    this(string text)
    {
        this.text = text;
        this.input = Input("string", text);
        readToken;
    }

    bool empty() const
    {
        return this.token.text.empty;
    }

    Token front() const
    {
        return this.token;
    }

    auto position() const
    {
        return this.tokenStart.position;
    }

    void popFront()
    in (!empty)
    {
        readToken;
    }

    private void readToken()
    {
        import std.uni : isAlpha, isNumber, isWhite;

        while (this.input.front.isWhite)
            this.input.popFront;

        this.tokenStart = this.input;

        const start = this.input.index;

        if (this.input.empty)
        {
            this.token = Token(Token.Kind.other, null);
            return;
        }

        const character = this.input.front;
        Token.Kind kind;

        if (character == '_')
            kind = readAnonymous;
        else if (character.isNumber)
            kind = readNumber;
        else if (character.isAlpha)
            kind = readName;
        else
        {
            kind = Token.Kind.other;
            this.input.popFront;
        }
        this.token = Token(kind, this.text[start .. this.input.index]);
    }

    private Token.Kind readAnonymous()
    {
        this.input.popFront;

        const digits = this.input.index;

        readNumber;
        return this.input.index > digits ? Token.Kind.anonymous : Token.Kind.other;
    }

    private Token.Kind readNumber()
    {
        import std.uni : isNumber;

        while (this.input.front.isNumber)
            this.input.popFront;
        return Token.Kind.number;
    }

    private Token.Kind readName()
    {
        import std.uni : isAlpha, isNumber, isUpper;

        const kind = this.input.front.isUpper ? Token.Kind.nonterminal : Token.Kind.terminal;

        for (auto character = this.input.front; character.isAlpha || (kind == Token.Kind.terminal && character.isNumber);
            character = this.input.front)
            this.input.popFront;
        return kind;
    }
}

package(gamma.grammar) bool isNonterminalName(string text)
{
    auto lexer = TestGrammarLexer(text);
    const token = lexer.front;

    return token.isNonterminal && token.text.length == text.length;
}

package(gamma) struct GrammarNotationParser
{
    private string context;
    TestGrammarLexer lexer;

    this(string text, string context)
    {
        this.context = context;
        this.lexer = TestGrammarLexer(text);
    }

    void expect(string spelling)
    {
        import std.format : format;

        if (this.lexer.front.text != spelling)
            fail(format!"expected '%s'"(spelling));
    }

    Token expectName(string diagnostic = "expected a name")
    {
        const token = this.lexer.front;

        if (!token.isTerminal && !token.isNonterminal)
            fail(diagnostic);
        return token;
    }

    void finish()
    {
        if (!this.lexer.empty)
            fail("unexpected input");
    }

    string diagnosticContext() const
    {
        import std.format : format;

        return format!"%s\n%s"(this.context, this.lexer.position);
    }

    void fail(string reason)
    {
        import std.format : format;

        throw new GrammarBuilderException(format!"%s\n%s"(reason, diagnosticContext));
    }
}

@("tokenize anonymous nonterminals and variable numbers separately")
unittest
{
    import std.algorithm : equal, map;

    const expected = [Token.Kind.nonterminal, Token.Kind.number, Token.Kind.anonymous,
        Token.Kind.terminal];

    assert(TestGrammarLexer("Tree١٢\u00A0_١ terminal2").map!(token => token.kind).equal(expected));
}

@("locate a token after a multibyte character on the second line")
unittest
{
    import gamma.util.Position : Position;

    auto lexer = TestGrammarLexer("skip\nä Ä12");
    const expected = Position("string", 2, 3, "ä Ä12");

    lexer.popFront;
    lexer.popFront;

    assert(lexer.position == expected);
}

@("builds separate and duplicate alternatives")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("Start", "Item _1");
            rule("Item", "token");
            rule("_1");
            rule("Item", "token");

            return grammar;
        }
    }

    with (testGrammar)
    {
        assert(startSymbol.toString == "Start");
        assert(rules.length == 3);
        assert(ruleOf(nonterminals[1]).alternatives.length == 2);
    }
}

@("lexical declarations require valid nonterminal names")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    foreach (name; ["_", "_A", "_1a", "word", "Start!"])
    {
        with (TestGrammarBuilder())
        {
            rule("Start", "token");
            lexical(name);

            auto error = collectException!GrammarBuilderException(grammar);

            assert(error !is null && error.msg.canFind("invalid or repeated lexical declaration"));
        }
    }
}
