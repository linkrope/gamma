module gamma.grammar.hyper.CanonicalGrammar;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.affixes.Term : Term;
import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;
import gamma.grammar.hyper.HyperSymbolNode : HyperSymbolNode;
import gamma.grammar.hyper.Params : Params;
import std.format : format;
import std.string : join;

/// Compare plain grammars.
public void assertEqual(Grammar actual, Grammar expected,
    string file = __FILE__, size_t line = __LINE__)
{
    assertEqualText(canonical(actual), canonical(expected), file, line);
}

/// Compare lowered hyper grammars, including their starred nonterminals.
public void assertEqual(HyperGrammar actual, HyperGrammar expected,
    string file = __FILE__, size_t line = __LINE__)
{
    assertEqualText(canonical(actual), canonical(expected), file, line);
}

private void assertEqualText(string actual, string expected, string file, size_t line)
{
    import core.exception : AssertError;

    if (actual != expected)
    {
        import diff : diff;

        throw new AssertError(format!"grammars differ (expected - / actual +):\n%s"(
                diff(expected, actual)), file, line);
    }
}

public string canonical(Grammar grammar)
in (grammar !is null && grammar.isPlain
    && grammar.startSymbol !is null && grammar.ruleOf(grammar.startSymbol) !is null)
{
    return canonicalGrammar(grammar, null);
}

public string canonical(HyperGrammar grammar)
in (grammar !is null && grammar.grammar.isPlain
    && grammar.startSymbol !is null && grammar.grammar.ruleOf(grammar.startSymbol) !is null)
{
    return canonicalGrammar(grammar.grammar, grammar);
}

private string canonicalGrammar(Grammar grammar, HyperGrammar hyperGrammar)
{
    import std.algorithm : sort;
    import std.range : chain;

    string[] declarations = null;

    foreach (root; grammar.starredNonterminals.byKey)
        declarations ~= format!"lexical %s"(root);
    foreach (nonterminal; grammar.nonterminals)
        if (grammar.ruleOf(nonterminal) is null)
            declarations ~= format!"nonterminal %s"(nonterminal);

    string[] startLines = null;
    string[] otherLines = null;

    foreach (rule; grammar.rules)
    {
        const name = rule.lhs.nonterminal.toString;
        auto lhs = cast(HyperLhsNode) rule.lhs;

        if (hyperGrammar !is null && lhs !is null && lhs.signature !is null && !lhs.signature.isEmpty)
            declarations ~= format!"signature %s %s"(name, lhs.signature);

        string[] lines = null;

        foreach (alternative; rule.alternatives)
            lines ~= alternative.toPrettyString(hyperGrammar);
        if (rule.lhs.nonterminal is grammar.startSymbol)
            startLines = lines;
        else
            otherLines ~= lines;
    }
    return chain(declarations.sort, startLines.sort, otherLines.sort).join("\n");
}

private string toPrettyString(Alternative alternative, HyperGrammar grammar)
{
    auto lhs = cast(HyperLhsNode) alternative.lhs;
    string line = alternative.lhs.nonterminal.toString;

    if (grammar !is null && lhs !is null)
        line ~= lhs.params.toPrettyString(grammar);
    line ~= ":";
    foreach (node; alternative.rhs)
    {
        auto symbol = cast(SymbolNode) node;

        assert(symbol !is null);

        line ~= format!" %s"(symbol.symbol.toString);
        if (grammar !is null)
            if (auto hyperSymbolNode = cast(HyperSymbolNode) symbol)
                line ~= hyperSymbolNode.params.toPrettyString(grammar);
    }
    return line;
}

private string toPrettyString(Params params, HyperGrammar grammar)
{
    if (params is null)
        return null;

    string[] values = null;

    foreach (term; grammar.terms(params.key))
        values ~= term.toPrettyString.quote;
    return format!" <%s>"(values.join(", "));
}

private string toPrettyString(Term term)
{
    import gamma.grammar.hyper.PrintingHyperVisitor : writeAffixForm;
    import std.array : appender;

    auto writer = appender!string;

    writer.writeAffixForm!("", terminal => terminal.toString.unquote)(term);
    return writer.data;
}

private string quote(string text)
{
    import std.json : JSONValue;

    return JSONValue(text).toString;
}

private string unquote(string text)
{
    import std.range : back, front;

    if (text.length > 1 && (text.front == '\'' || text.front == '"' || text.front == '`') && text.back == text.front)
        return text[1 .. $ - 1];

    return text;
}
