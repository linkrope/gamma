/**
 * Test grammar notation shared by TestGrammarBuilder and TestHyperGrammarBuilder.
 *
 * Collect declarations in any order; grammar constructs the result.
 * Each rule takes a left side and an optional right side for one alternative.
 * Omit the right side for an empty alternative. The first rule supplies the start symbol.
 * In rule text, nonterminal names contain Unicode letters and start with an uppercase letter.
 * Anonymous nonterminals use _ followed by Unicode numeric characters.
 * Other names starting with a Unicode letter are terminals and are stored in single quotes.
 * Declare additional nonterminals with nonterminal and starred nonterminals with starred.
 * Both take exact symbol names.
 * Nonterminals may have no rules.
 * Duplicate alternatives are retained, and whitespace is allowed between tokens.
 * Declare lowered EBNF rules with group, option or repetition. Options and
 * repetitions end with the generated empty alternative; each repetition body
 * ends with the generated self-reference. Anonymous names denote inline operators.
 *
 * Use TestHyperGrammarBuilder for affixes.
 * Declare each parameterized nonterminal once with signature, using + for output and - for input domains.
 * Omit brackets for zero parameters.
 * Variables are domain names with optional numeric suffixes and ! for inequality.
 * Composite terms name their domain and alternative,
 * with children in parentheses when present, for example Tree.add(Tree1, Tree.leaf).
 * Each nested composite names its domain. The meta alternatives are inferred;
 * inconsistent child domains or arities are rejected.
 *
 * ---
 * with (TestHyperGrammarBuilder())
 * {
 *     signature("Start", "<+ Tree>");
 *     starred("Word");
 *     rule("Start<Tree.leaf>", "Word");
 *     rule("Word", "letter");
 *     return hyperGrammar;
 * }
 * ---
 *
 * The hyper-grammar builder also provides hyperGrammar and metaGrammar factories.
 * Contracts and assertions report invalid construction.
 * For lowering comparisons, use GrammarDiff's diff
 * with the real lowered grammar and an independent expected fixture;
 * see EBNFConverter_test for examples.
 */
module gamma.grammar.TestGrammarBuilder;

import gamma.grammar.Grammar;
import gamma.grammar.GrammarBuilder;
import gamma.grammar.Nonterminal;
import gamma.grammar.Rule : Rule;
import io : Input, Position;
import std.algorithm : canFind;
import std.exception : enforce;
import std.format : format;
import std.range : empty;
import std.typecons : Tuple;

struct TestGrammarBuilder
{
    mixin TestGrammarVocabulary;

    private Rule.OperatorKind[string] operatorKindByName;

    public void group(string name)
    {
        this.operatorKindByName[name] = Rule.OperatorKind.group;
    }

    public void option(string name)
    {
        this.operatorKindByName[name] = Rule.OperatorKind.option;
    }

    public void repetition(string name)
    {
        this.operatorKindByName[name] = Rule.OperatorKind.repetition;
    }

    public Grammar grammar()
    in (!this.rules.empty, "no rules were supplied")
    {
        import std.range : front;

        GrammarBuilder builder;
        auto start = builder.addRule(this.rules.front);

        foreach (text; this.rules[1 .. $])
            builder.addRule(text);
        foreach (name; this.nonterminalNames)
            builder.buildNonterminal(name);
        foreach (name; this.starredNonterminalNames)
        {
            auto nonterminal = builder.nonterminalMap.get(name, null);

            assert(nonterminal !is null, format!"undefined starred nonterminal '%s'"(name));

            builder.star(nonterminal);
        }

        import std.algorithm : startsWith;
        import std.typecons : No, Yes;

        Rule.Lowering[Nonterminal] loweringByNonterminal = null;

        foreach (name, kind; this.operatorKindByName)
        {
            auto nonterminal = builder.nonterminalMap.get(name, null);

            assert(nonterminal !is null && !builder.alternativesMap[nonterminal.index].empty,
                format!"undefined lowered operator '%s'"(name));
            loweringByNonterminal[nonterminal] = Rule.Lowering(kind,
                name.startsWith("_") ? Yes.inlineOperator : No.inlineOperator);
        }
        return builder.buildGrammar(start, loweringByNonterminal);
    }
}

alias RuleText = Tuple!(string, "lhs", string, "rhs");

package(gamma.grammar) mixin template TestGrammarVocabulary()
{
    private RuleText[] rules = null;

    private string[] starredNonterminalNames = null;

    private string[] nonterminalNames = null;

    public void rule(const string lhs, const string rhs = null)
    {
        this.rules ~= RuleText(lhs, rhs);
    }

    public void starred(const string name)
    {
        this.starredNonterminalNames ~= name;
    }

    public void nonterminal(const string name)
    {
        this.nonterminalNames ~= name;
    }
}

/// Finds a grammar symbol by its notation name.
public auto symbol(Grammar grammar, string name)
{
    import gamma.grammar.Symbol : Symbol;

    foreach (nonterminal; grammar.nonterminals)
        if (nonterminal.toString == name)
            return cast(Symbol) nonterminal;
    foreach (terminal; grammar.terminals)
        if (terminal.toString == name.quote)
            return cast(Symbol) terminal;

    assert(0, format!"unknown grammar symbol '%s'"(name));
}

private Nonterminal addRule(ref GrammarBuilder builder, RuleText ruleText)
{
    import gamma.grammar.Alternative : Alternative;
    import gamma.grammar.LhsNode : LhsNode;
    import gamma.grammar.Node : Node;
    import gamma.grammar.SymbolNode : SymbolNode;

    const rule = ruleText.parse;
    auto lhs = builder.buildNonterminal(rule.lhs.text);
    Node[] rhs = null;

    foreach (symbol; rule.rhs)
    {
        if (symbol.isTerminal)
            rhs ~= new SymbolNode(builder.buildTerminal(symbol.text.quote), symbol.position);
        else
            rhs ~= new SymbolNode(builder.buildNonterminal(symbol.text), symbol.position);
    }
    builder.add(new Alternative(new LhsNode(lhs, rule.lhs.position), rhs, rule.lhs.position));
    return lhs;
}

private auto parse(RuleText ruleText)
{
    import std.typecons : tuple;

    return tuple!("lhs", "rhs")(parseLHS(ruleText), parseRHS(ruleText));
}

private Token parseLHS(RuleText ruleText)
{
    auto lexer = TestGrammarLexer(ruleText.lhs);

    try
    {
        const lhs = lexer.front;

        enforce(lhs.isTerminal || lhs.isNonterminal, "name expected");
        enforce(lhs.isNonterminal, "expected nonterminal on left-hand side");

        lexer.popFront;

        enforce(lexer.empty, "unexpected input");

        return lhs;
    }
    catch (Exception error)
    {
        assert(0, format!"%s\nrule %s: %s.\nleft-hand side\n%s"(
                error.msg, ruleText.lhs, ruleText.rhs, lexer.position));
    }
}

private Token[] parseRHS(RuleText ruleText)
{
    auto lexer = TestGrammarLexer(ruleText.rhs);

    try
    {
        Token[] rhs = null;

        while (!lexer.empty)
        {
            const token = lexer.front;

            enforce(token.isTerminal || token.isNonterminal, "name expected");

            rhs ~= token;
            lexer.popFront;
        }
        return rhs;
    }
    catch (Exception error)
    {
        assert(0, format!"%s\nrule %s: %s.\nright-hand side\n%s"(
                error.msg, ruleText.lhs, ruleText.rhs, lexer.position));
    }
}

/// Wraps the text in single quotes and preserves its contents verbatim.
package(gamma.grammar) string quote(string text)
in (!text.canFind('\''), format!"invalid text: %s"(text))
{
    return format!"'%s'"(text);
}

@("quoting rejects an embedded single quote")
unittest
{
    import core.exception : AssertError;
    import std.exception : collectException;

    auto error = collectException!AssertError(quote("'"));

    assert(error !is null && error.msg.canFind("invalid text: '"));
}

@("syntax errors identify their rule and position")
unittest
{
    import core.exception : AssertError;
    import std.exception : collectException;

    with (TestGrammarBuilder())
    {
        rule("Start", "token | other");

        auto error = collectException!AssertError(grammar);

        assert(error !is null);
        assert(error.msg.canFind("rule Start: token | other.\nright-hand side\nstring:1:7"));
    }
}

@("plain grammar nodes retain positions from rule text")
unittest
{
    import std.range : front;

    with (TestGrammarBuilder())
    {
        rule("  Start", "\n  token");

        auto alternative = grammar.rules.front.alternatives.front;
        const lhsPosition = Position("string", 1, 3, "  Start");
        const rhsPosition = Position("string", 2, 3, "  token");

        assert(alternative.position == lhsPosition);
        assert(alternative.lhs.position == lhsPosition);
        assert(alternative.rhs.front.position == rhsPosition);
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
        terminal,
        nonterminal,
        anonymous,
        number,
        other,
        end,
    }

    Kind kind;

    string text;

    Position position;
}

package(gamma) bool isTerminal(const Token token)
{
    return token.kind == Token.Kind.terminal;
}

package(gamma) bool isNonterminal(const Token token)
{
    return token.kind == Token.Kind.nonterminal || token.kind == Token.Kind.anonymous;
}

package(gamma) struct TestGrammarLexer
{
    private Input input;

    private Token token;

    this(string text)
    {
        this.input = Input("string", text);
        readToken;
    }

    bool empty() const
    {
        return this.token.kind == Token.Kind.end;
    }

    Token front() const
    {
        return this.token;
    }

    Position position() const
    {
        return this.token.position;
    }

    void popFront()
    in (!empty)
    {
        readToken;
    }

    private void readToken()
    {
        import std.uni : isAlpha, isNumber, isWhite;

        while (!this.input.empty && this.input.front.isWhite)
            this.input.popFront;

        const start = this.input.index;
        const position = this.input.position;

        if (this.input.empty)
        {
            this.token = Token(Token.Kind.end, null, position);
            return;
        }

        Token.Kind kind = void;

        if (this.input.front == '_')
            kind = readAnonymous;
        else if (this.input.front.isNumber)
            kind = readNumber;
        else if (this.input.front.isAlpha)
            kind = readName;
        else
        {
            kind = Token.Kind.other;
            this.input.popFront;
        }
        this.token = Token(kind, this.input.sliceFrom(start).idup, position);
    }

    private Token.Kind readAnonymous()
    {
        this.input.popFront;

        const index = this.input.index;

        readNumber;
        return this.input.index > index ? Token.Kind.anonymous : Token.Kind.other;
    }

    private Token.Kind readNumber()
    {
        import std.uni : isNumber;

        while (!this.input.empty && this.input.front.isNumber)
            this.input.popFront;

        return Token.Kind.number;
    }

    private Token.Kind readName()
    {
        import std.uni : isAlpha, isUpper;

        const kind = this.input.front.isUpper ? Token.Kind.nonterminal : Token.Kind.terminal;

        while (!this.input.empty && this.input.front.isAlpha)
            this.input.popFront;

        return kind;
    }
}

@("tokenize names and numbers")
unittest
{
    import std.algorithm : equal, map;

    const expected = [
        Token.Kind.nonterminal,
        Token.Kind.number,
        Token.Kind.anonymous,
        Token.Kind.terminal,
        Token.Kind.number,
    ];

    assert(TestGrammarLexer("Tree12 _1 terminal2").map!(token => token.kind).equal(expected));
}

@("builds separate alternatives")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("Start", "Item _1");
            rule("Item", "token");
            rule("_1");
            rule("Item", "other");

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

static foreach (name; ["_", "_A", "_1a", "word", "Start!", "Tree١٢\u00A0_١"])
{
    @("declare and star unused nonterminal by exact name: " ~ name)
    unittest
    {
        import std.range : walkLength;

        auto builder = TestGrammarBuilder();

        with (builder)
        {
            rule("Start", "token");
            starred(name);
            nonterminal(name);
        }

        with (builder.grammar)
        {
            auto roots = starredNonterminals.byKey;

            assert(roots.walkLength == 1);

            auto nonterminal = roots.front;

            assert(nonterminal.toString == name);
            assert(ruleOf(nonterminal) is null);
        }
    }
}

@("unknown starred name is rejected when building the grammar")
unittest
{
    import core.exception : AssertError;
    import std.exception : collectException;

    with (TestGrammarBuilder())
    {
        rule("Start", "word");
        starred("word");

        auto error = collectException!AssertError(grammar);

        assert(error !is null && error.msg.canFind("undefined starred nonterminal 'word'"));
    }
}
