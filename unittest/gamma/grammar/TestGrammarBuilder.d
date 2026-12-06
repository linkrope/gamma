/**
 * Test grammar notation shared by TestGrammarBuilder and TestHyperGrammarBuilder.
 *
 * Collect declarations in any order; grammar or build constructs the result.
 * Each rule is one alternative without a trailing period or |. An empty right
 * side is allowed, and the first rule supplies the start symbol. Uppercase
 * names and _ followed by digits are nonterminals; lowercase names are
 * terminals. Declare lexical roots once with lexical. Duplicate alternatives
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
 * auto fixture = TestHyperGrammarBuilder();
 * with (fixture)
 * {
 *     signature("Start", "<+ Tree>");
 *     lexical("Word");
 *     rule("Start<Tree.leaf> : Word");
 *     rule("Word : letter");
 * }
 * auto built = fixture.build;
 * ---
 *
 * build exposes the grammar and lexicalRoots; the hyper builder also exposes
 * hyperGrammar and metaGrammar. Its grammar view retains hyper nodes; consumers
 * requiring plain nodes need an explicit projection. Invalid setup raises
 * GrammarSetupException. For lowering comparisons, use CanonicalGrammar's
 * assertEqual with the real lowered grammar and an independent expected fixture;
 * see EBNFConverter_test for examples.
 */
module gamma.grammar.TestGrammarBuilder;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarBuilder : GrammarBuilder;
import gamma.grammar.Nonterminal : Nonterminal;

/// A malformed test fixture, as distinct from a failure in the system under test.
class GrammarSetupException : Exception
{
    this(string message)
    {
        super("Grammar fixture setup: " ~ message);
    }
}

/// Collects one plain grammar alternative per rule call.
struct TestGrammarBuilder
{
    private string[] rules;
    private string[] lexicalNames;

    void rule(string text)
    {
        this.rules ~= text;
    }

    void lexical(string name)
    {
        this.lexicalNames ~= name;
    }

    Grammar grammar()
    {
        return build.grammar;
    }

    BuiltGrammar build()
    {
        if (this.rules.length == 0)
            throw new GrammarSetupException("no rules were supplied");

        GrammarBuilder builder;
        Nonterminal start;
        string[string] references;
        bool[string] definitions;

        foreach (ruleIndex, text; this.rules)
            addRule(builder, text, ruleIndex + 1, start, references, definitions);

        auto grammar = builder.getGrammar(start);

        if (grammar is null)
            reportUndefinedReferences(references, definitions);

        auto roots = findLexicalRoots(grammar, this.lexicalNames);

        return BuiltGrammar(grammar, roots);
    }
}

/// Finds a symbol in a built fixture grammar by its notation name.
auto fixtureSymbol(Grammar grammar, string name)
{
    import gamma.grammar.Symbol : Symbol;

    foreach (nonterminal; grammar.nonterminals)
        if (nonterminal.toString == name)
            return cast(Symbol) nonterminal;
    foreach (terminal; grammar.terminals)
        if (terminal.toString == name)
            return cast(Symbol) terminal;
    throw new GrammarSetupException("unknown fixture symbol '" ~ name ~ "'");
}

private void addRule(ref GrammarBuilder builder, string text, size_t ruleNumber, ref Nonterminal start,
    ref string[string] references, ref bool[string] definitions)
{
    import gamma.grammar.Alternative : Alternative;
    import gamma.grammar.LhsNode : LhsNode;
    import gamma.grammar.Node : Node;
    import gamma.grammar.SymbolNode : SymbolNode;
    import gamma.util.Position : Position;
    import std.format : format;

    auto parser = RuleParser(text, ruleNumber);
    const lhsName = parser.name;

    if (!isNonterminal(lhsName))
        parser.fail("expected a nonterminal on the left-hand side");

    auto lhs = builder.buildNonterminal(lhsName);

    definitions[lhsName] = true;
    if (start is null)
        start = lhs;
    parser.colon;

    Node[] rhs;

    while (!parser.done)
    {
        const name = parser.name;

        if (isNonterminal(name))
        {
            rhs ~= new SymbolNode(builder.buildNonterminal(name), Position.init);
            references[name] = format!"rule %s in '%s'"(ruleNumber, text);
        }
        else
            rhs ~= new SymbolNode(builder.buildTerminal(name), Position.init);
    }
    builder.add(new Alternative(new LhsNode(lhs, Position.init), rhs, Position.init));
}

private void reportUndefinedReferences(string[string] references, bool[string] definitions)
{
    import std.format : format;

    foreach (name, context; references)
        if (name !in definitions)
            throw new GrammarSetupException(format!"%s: nonterminal '%s' has no rule"(context, name));
    assert(false, "undefined nonterminal was not recorded");
}

private Nonterminal[] findLexicalRoots(Grammar grammar, string[] lexicalNames)
{
    import std.format : format;

    Nonterminal[] roots;
    bool[string] seen;

    foreach (name; lexicalNames)
    {
        if (!isNonterminal(name) || name in seen)
            throw new GrammarSetupException(format!"invalid or repeated lexical declaration '%s'"(name));

        Nonterminal root;

        foreach (nonterminal; grammar.nonterminals)
            if (nonterminal.toString == name)
                root = nonterminal;
        if (root is null)
            throw new GrammarSetupException(format!"lexical nonterminal '%s' has no rule"(name));
        seen[name] = true;
        roots ~= root;
    }
    return roots;
}

struct BuiltGrammar
{
    Grammar grammar;
    Nonterminal[] lexicalRoots;
}

@("lexical declarations can precede rules")
unittest
{
    auto fixture = TestGrammarBuilder();

    fixture.lexical("Word");
    fixture.rule("Start : Word");
    fixture.rule("Word : letter");
    auto built = fixture.build;

    assert(built.lexicalRoots.length == 1);
    assert(built.lexicalRoots[0] is built.grammar.nonterminals[1]);
}

@("fixture syntax errors identify their rule and position")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto fixture = TestGrammarBuilder();

    fixture.rule("Start: token | other");

    auto error = collectException!GrammarSetupException(fixture.grammar);

    assert(error !is null);
    assert(error.msg.canFind("rule 1, column 14"));
    assert(error.msg.canFind("Start: token | other"));
}

@("undefined nonterminals are reported as fixture setup errors")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto fixture = TestGrammarBuilder();

    fixture.rule("Start: Missing");

    auto error = collectException!GrammarSetupException(fixture.grammar);

    assert(error !is null);
    assert(error.msg.canFind("rule 1"));
    assert(error.msg.canFind("Missing"));
}

/// Whether a name follows the fixture notation for a nonterminal.
bool isNonterminal(string name)
{
    import std.algorithm : all;
    import std.ascii : isAlphaNum, isDigit, isUpper;

    if (name.length == 0)
        return false;
    if (name[0] == '_')
        return name.length > 1 && name[1 .. $].all!isDigit;
    return name[0].isUpper && name.all!isAlphaNum;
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

        throw new GrammarSetupException(format!"rule %s, column %s in '%s': %s"(
                this.ruleNumber, this.offset + 1, this.text, reason));
    }
}

@("builds separate and duplicate alternatives")
unittest
{
    auto fixture = TestGrammarBuilder();

    fixture.rule("Start: Item _1");
    fixture.rule("Item: token");
    fixture.rule("_1:");
    fixture.rule("Item: token");
    auto grammar = fixture.grammar;

    assert(grammar.startSymbol.toString == "Start");
    assert(grammar.rules.length == 3);
    assert(grammar.ruleOf(grammar.nonterminals[1]).alternatives.length == 2);
}

@("lexical declarations require valid nonterminal names")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    foreach (name; ["_", "_A", "_1a", "word", "Start!"])
    {
        auto fixture = TestGrammarBuilder();

        fixture.rule("Start: token");
        fixture.lexical(name);

        auto error = collectException!GrammarSetupException(fixture.build);

        assert(error !is null && error.msg.canFind("invalid or repeated lexical declaration"));
    }
}
