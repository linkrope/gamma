module gamma.grammar.hyper.GrammarDiff;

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

/**
 * Return an empty string for matching plain grammars, or a line diff with
 * expected lines marked '-' and actual lines marked '+'.
 * Meta grammars can be compared without a start symbol.
 */
public string diff(Grammar actual, Grammar expected)
{
    return diffText(actual.canonical, expected.canonical);
}

/// Return the same diff for lowered hyper grammars, including their affixes.
public string diff(HyperGrammar actual, HyperGrammar expected)
{
    return diffText(actual.canonical, expected.canonical);
}

private string diffText(string actual, string expected)
{
    import diff : diff;

    if (actual == expected)
        return "";

    return diff(expected, actual);
}

public string canonical(Grammar grammar)
in (grammar !is null && grammar.isPlain
    && (grammar.startSymbol is null || grammar.ruleOf(grammar.startSymbol) !is null))
{
    return canonicalText(grammar, null);
}

public string canonical(HyperGrammar grammar)
in (grammar !is null && grammar.grammar.isPlain
    && grammar.startSymbol !is null && grammar.grammar.ruleOf(grammar.startSymbol) !is null)
{
    return canonicalText(grammar.grammar, grammar);
}

private string canonicalText(Grammar grammar, HyperGrammar hyperGrammar)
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
