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
import std.string : join, split;

/// Compare lowered hyper grammars, optionally including their lexical roots.
void assertEqual(HyperGrammar actual, HyperGrammar expected,
    Nonterminal[] actualLexical = null, Nonterminal[] expectedLexical = null,
    string file = __FILE__, size_t line = __LINE__)
{
    const actualText = canonical(actual, actualLexical);
    const expectedText = canonical(expected, expectedLexical);

    if (actualText != expectedText)
        throw new AssertError("hyper grammars differ (expected - / actual +):\n" ~ lineDiff(expectedText, actualText),
            file, line);
}

string canonical(HyperGrammar grammar, Nonterminal[] lexicalRoots = null)
{
    if (grammar is null || !grammar.grammar.isPlain)
        throw new Exception("canonical grammar requires a lowered hyper grammar");

    string[] declarations;
    string[] startLines;
    string[] otherLines;

    foreach (root; lexicalRoots)
        declarations ~= "lexical " ~ root.toString;
    foreach (rule; grammar.grammar.rules)
    {
        const name = rule.lhs.nonterminal.toString;
        auto lhs = cast(HyperLhsNode) rule.lhs;

        if (lhs !is null && lhs.signature !is null && !lhs.signature.isEmpty)
            declarations ~= "signature " ~ name ~ " " ~ lhs.signature.toString;

        string[] lines;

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
    return (declarations ~ startLines ~ otherLines).join("\n");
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
    import std.ascii : isAlphaNum;
    import std.algorithm : all;

    return name.length > 0 && name[0] >= 'a' && name[0] <= 'z' && name.all!isAlphaNum;
}

private string symbolName(string name)
{
    if (name.length >= 2 && (name[0] == '\'' || name[0] == '"' || name[0] == '`') && name[$ - 1] == name[0])
        return name[1 .. $ - 1];
    return name;
}

// The insertion/deletion path follows dshould's multiline Levenshtein diff,
// with a single combined view and no terminal colors.
private string lineDiff(string expected, string actual)
{
    auto before = expected.split("\n");
    auto after = actual.split("\n");
    auto costs = new size_t[]((before.length + 1) * (after.length + 1));
    const columns = after.length + 1;

    foreach_reverse (i; 0 .. before.length + 1)
        foreach_reverse (j; 0 .. after.length + 1)
        {
            if (i == before.length)
                costs[i * columns + j] = after.length - j;
            else if (j == after.length)
                costs[i * columns + j] = before.length - i;
            else if (before[i] == after[j])
                costs[i * columns + j] = costs[(i + 1) * columns + j + 1];
            else
                costs[i * columns + j] = 1 + (costs[(i + 1) * columns + j] < costs[i * columns + j + 1]
                        ? costs[(i + 1) * columns + j] : costs[i * columns + j + 1]);
        }

    string[] lines;
    size_t i;
    size_t j;

    while (i < before.length || j < after.length)
    {
        if (i < before.length && j < after.length && before[i] == after[j])
            lines ~= " " ~ before[i++];
        else if (i < before.length && (j == after.length || costs[(i + 1) * columns + j] <= costs[i * columns + j + 1]))
            lines ~= "-" ~ before[i++];
        else
            lines ~= "+" ~ after[j++];
    }
    return lines.join("\n");
}
