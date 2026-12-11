/**
 * Test grammar notation shared by TestGrammarBuilder and TestHyperGrammarBuilder.
 *
 * Collect declarations in any order; grammar constructs the result.
 * Each rule is one alternative without a trailing period or |. An empty right
 * side is allowed, and the first rule supplies the start symbol. Uppercase
 * names and _ followed by digits are nonterminals; lowercase names are
 * terminals. Declare additional nonterminals with nonterminal and lexical roots
 * with lexical. Nonterminals may have no rules. Duplicate alternatives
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
 *     rule("Start<Tree.leaf> : Word");
 *     rule("Word : letter");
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
import std.exception : enforce;

/// A malformed test fixture, as distinct from a failure in the system under test.
class GrammarBuilderException : Exception
{
    this(string message, string file = __FILE__, size_t line = __LINE__)
    {
        super("Grammar fixture setup: " ~ message, file, line);
    }
}

/// Collects one plain grammar alternative per rule call.
struct TestGrammarBuilder
{
    private string[] rules;
    private string[] lexicalNames;
    private string[] nonterminalNames;

    void rule(string text)
    {
        this.rules ~= text;
    }

    void lexical(string name)
    {
        this.lexicalNames ~= name;
    }

    void nonterminal(string name)
    {
        enforce!GrammarBuilderException(isNonterminal(name), "invalid nonterminal declaration '" ~ name ~ "'");

        this.nonterminalNames ~= name;
    }

    Grammar grammar()
    {
        import std.range : empty;

        enforce!GrammarBuilderException(!this.rules.empty, "no rules were supplied");

        GrammarBuilder builder;
        Nonterminal start;
        foreach (ruleIndex, text; this.rules)
            addRule(builder, text, ruleIndex + 1, start);
        foreach (name; this.nonterminalNames)
            builder.buildNonterminal(name);

        auto grammar = builder.buildGrammar(start);
        auto roots = findLexicalRoots(grammar, this.lexicalNames);

        foreach (root; roots)
            builder.star(root);
        return builder.buildGrammar(start);
    }
}

/// Finds a grammar symbol by its notation name.
auto symbolByName(Grammar grammar, string name)
{
    import gamma.grammar.Symbol : Symbol;

    foreach (nonterminal; grammar.nonterminals)
        if (nonterminal.toString == name)
            return cast(Symbol) nonterminal;
    foreach (terminal; grammar.terminals)
        if (terminal.toString == name)
            return cast(Symbol) terminal;
    throw new GrammarBuilderException("unknown grammar symbol '" ~ name ~ "'");
}

private void addRule(ref GrammarBuilder builder, string text, size_t ruleNumber, ref Nonterminal start)
{
    import gamma.grammar.Alternative : Alternative;
    import gamma.grammar.LhsNode : LhsNode;
    import gamma.grammar.Node : Node;
    import gamma.grammar.SymbolNode : SymbolNode;
    import gamma.util.Position : Position;

    auto parser = RuleParser(text, ruleNumber);
    const lhsName = parser.name;

    if (!isNonterminal(lhsName))
        parser.fail("expected a nonterminal on the left-hand side");

    auto lhs = builder.buildNonterminal(lhsName);

    if (start is null)
        start = lhs;
    parser.colon;

    Node[] rhs;

    while (!parser.done)
    {
        const name = parser.name;

        if (isNonterminal(name))
            rhs ~= new SymbolNode(builder.buildNonterminal(name), Position.init);
        else
            rhs ~= new SymbolNode(builder.buildTerminal(name), Position.init);
    }
    builder.add(new Alternative(new LhsNode(lhs, Position.init), rhs, Position.init));
}

private Nonterminal[] findLexicalRoots(Grammar grammar, string[] lexicalNames)
{
    import std.format : format;

    Nonterminal[] roots;
    bool[string] seen;

    foreach (name; lexicalNames)
    {
        enforce!GrammarBuilderException(isNonterminal(name) && name !in seen,
            format!"invalid or repeated lexical declaration '%s'"(name));

        Nonterminal root;

        foreach (nonterminal; grammar.nonterminals)
            if (nonterminal.toString == name)
                root = nonterminal;

        enforce!GrammarBuilderException(root !is null, format!"lexical nonterminal '%s' has no rule"(name));

        seen[name] = true;
        roots ~= root;
    }
    return roots;
}

@("lexical declarations can precede rules")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            lexical("Word");
            rule("Start : Word");
            rule("Word : letter");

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
        rule("Start: token | other");

        auto error = collectException!GrammarBuilderException(grammar);

        assert(error !is null);
        assert(error.msg.canFind("rule 1, column 14"));
        assert(error.msg.canFind("Start: token | other"));
    }
}

@("nonterminals without rules are retained")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("Start: Missing");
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

/// Whether a name follows the fixture notation for a nonterminal.
bool isNonterminal(string name)
{
    import std.algorithm : all;
    import std.ascii : isAlphaNum, isDigit, isUpper;
    import std.range : empty, front;

    if (name.empty)
        return false;
    if (name.front == '_')
        return name.length > 1 && name[1 .. $].all!isDigit;
    return name.front.isUpper && name.all!isAlphaNum;
}

private struct RuleParser
{
    string text;
    size_t ruleNumber;
    size_t offset;

    void skipWhitespace()
    {
        import std.ascii : isWhite;

        while (this.offset < this.text.length && this.text[this.offset].isWhite)
            ++this.offset;
    }

    bool done()
    {
        skipWhitespace;
        return this.offset == this.text.length;
    }

    string name()
    {
        import std.ascii : isAlpha, isAlphaNum, isDigit;

        skipWhitespace;

        const start = this.offset;

        if (this.offset == this.text.length)
            fail("expected a symbol name");
        if (this.text[this.offset] == '_')
        {
            ++this.offset;
            while (this.offset < this.text.length && this.text[this.offset].isDigit)
                ++this.offset;
            if (this.offset == start + 1)
                fail("expected digits after '_'");
        }
        else if (this.text[this.offset].isAlpha)
        {
            ++this.offset;
            while (this.offset < this.text.length && this.text[this.offset].isAlphaNum)
                ++this.offset;
        }
        else
            fail("expected a symbol name");
        return this.text[start .. this.offset];
    }

    void colon()
    {
        skipWhitespace;
        if (this.offset == this.text.length || this.text[this.offset] != ':')
            fail("expected ':'");
        ++this.offset;
    }

    void fail(string reason)
    {
        import std.format : format;

        throw new GrammarBuilderException(format!"rule %s, column %s in '%s': %s"(
                this.ruleNumber, this.offset + 1, this.text, reason));
    }
}

@("builds separate and duplicate alternatives")
unittest
{
    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("Start: Item _1");
            rule("Item: token");
            rule("_1:");
            rule("Item: token");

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
            rule("Start: token");
            lexical(name);

            auto error = collectException!GrammarBuilderException(grammar);

            assert(error !is null && error.msg.canFind("invalid or repeated lexical declaration"));
        }
    }
}
