module gamma.grammar.hyper.CanonicalGrammar;

import core.exception : AssertError;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.Terminal : Terminal;
import gamma.grammar.affixes.Composite : Composite;
import gamma.grammar.affixes.Term : Term;
import gamma.grammar.affixes.Variable : Variable;
import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;
import gamma.grammar.hyper.HyperSymbolNode : HyperSymbolNode;
import gamma.grammar.hyper.Params : Params;
import std.algorithm : sort;
import std.string : join;

/// Compare lowered hyper grammars, including their starred nonterminals.
public void assertEqual(HyperGrammar actual, HyperGrammar expected,
    string file = __FILE__, size_t line = __LINE__)
{
    const actualText = canonical(actual);
    const expectedText = canonical(expected);

    if (actualText != expectedText)
    {
        import diff : diff;
        import std.array : appender;

        auto output = appender!string();

        diff(output, expectedText, actualText);
        throw new AssertError("hyper grammars differ (expected - / actual +):\n" ~ output.data, file, line);
    }
}

public string canonical(HyperGrammar grammar)
in (grammar !is null && grammar.grammar.isPlain)
{
    import std.range : chain;

    string[] declarations = null;
    string[] startLines = null;
    string[] otherLines = null;

    foreach (root; grammar.starredNonterminals.byKey)
        declarations ~= "lexical " ~ root.toString;
    foreach (rule; grammar.grammar.rules)
    {
        const name = rule.lhs.nonterminal.toString;
        auto lhs = cast(HyperLhsNode) rule.lhs;

        if (lhs !is null && lhs.signature !is null && !lhs.signature.isEmpty)
            declarations ~= "signature " ~ name ~ " " ~ lhs.signature.toString;

        string[] lines = null;

        foreach (alternative; rule.alternatives)
            lines ~= canonicalAlternative(grammar, alternative);
        lines.sort;
        if (rule.lhs.nonterminal is grammar.startSymbol)
            startLines = lines;
        else
            otherLines ~= lines;
    }
    declarations.sort;
    otherLines.sort;
    return chain(declarations, startLines, otherLines).join("\n");
}

private string canonicalAlternative(HyperGrammar grammar, Alternative alternative)
{
    auto lhs = cast(HyperLhsNode) alternative.lhs;
    string line = alternative.lhs.nonterminal.toString;

    if (lhs !is null)
        line ~= canonicalParams(grammar, lhs.params);
    line ~= ":";
    foreach (node; alternative.rhs)
    {
        auto symbol = cast(SymbolNode) node;

        if (symbol is null)
            throw new Exception("canonical grammar encountered an unlowered node");
        line ~= " " ~ canonicalSymbol(symbol);
        if (auto hyper = cast(HyperSymbolNode) symbol)
            line ~= canonicalParams(grammar, hyper.params);
    }
    return line;
}

private string canonicalParams(HyperGrammar grammar, Params params)
{
    if (params is null)
        return "";

    string[] values;

    foreach (term; grammar.terms(params.key))
        values ~= canonicalTerm(term);
    return " <" ~ values.join(", ") ~ ">";
}

private string canonicalTerm(Term term)
{
    if (auto variable = cast(Variable) term)
        return variable.toString;
    if (auto composite = cast(Composite) term)
        return canonicalComposite(composite);
    throw new Exception("unsupported affix term in canonical grammar");
}

private string canonicalComposite(Composite composite)
{
    auto alternative = composite.alternative;
    auto rhs = alternative.rhs;

    if (rhs.length != composite.terms.length + 1)
        throw new Exception("unsupported meta alternative: expected a name followed by child domains");

    auto head = cast(SymbolNode) rhs[0];

    if (head is null || cast(Terminal) head.symbol is null)
        throw new Exception("unsupported meta alternative: expected an identifying terminal");
    foreach (node; rhs[1 .. $])
    {
        auto symbol = cast(SymbolNode) node;

        if (symbol is null || cast(Nonterminal) symbol.symbol is null)
            throw new Exception("unsupported meta alternative: expected child domains");
    }

    string[] children;

    foreach (child; composite.terms)
        children ~= canonicalTerm(child);

    const name = symbolName(head.symbol.toString);

    if (!isFixtureTerminal(name))
        throw new Exception("unsupported meta alternative name: " ~ head.symbol.toString);

    const domain = alternative.lhs.nonterminal.toString;

    return domain ~ "." ~ name ~ (children.length ? "(" ~ children.join(", ") ~ ")" : "");
}

private string canonicalSymbol(SymbolNode symbol)
{
    const name = symbol.symbol.toString;

    if (cast(Terminal) symbol.symbol !is null)
    {
        const unquoted = symbolName(name);

        if (isFixtureTerminal(unquoted))
            return unquoted;
    }
    return name;
}

private bool isFixtureTerminal(string name)
{
    import std.ascii : isAlphaNum, isLower;
    import std.algorithm : all;

    return name.length > 0 && name[0].isLower && name.all!isAlphaNum;
}

private string symbolName(string name)
{
    if (name.length >= 2 && (name[0] == '\'' || name[0] == '"' || name[0] == '`') && name[$ - 1] == name[0])
        return name[1 .. $ - 1];
    return name;
}
