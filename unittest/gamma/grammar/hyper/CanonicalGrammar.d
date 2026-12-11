module gamma.grammar.hyper.CanonicalGrammar;

import core.exception : AssertError;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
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
import std.format : format;
import std.string : join;

/// Compare plain grammars.
public void assertEqual(Grammar actual, Grammar expected,
    string file = __FILE__, size_t line = __LINE__)
{
    assertCanonicalEqual(canonical(actual), canonical(expected), file, line);
}

/// Compare lowered hyper grammars, including their starred nonterminals.
public void assertEqual(HyperGrammar actual, HyperGrammar expected,
    string file = __FILE__, size_t line = __LINE__)
{
    assertCanonicalEqual(canonical(actual), canonical(expected), file, line);
}

private void assertCanonicalEqual(string actualText, string expectedText, string file, size_t line)
{
    if (actualText != expectedText)
    {
        import diff : diff;
        import std.array : appender;

        auto output = appender!string;

        diff(output, expectedText, actualText);
        throw new AssertError(format!"grammars differ (expected - / actual +):\n%s"(output.data), file, line);
    }
}

public string canonical(Grammar grammar)
in (grammar !is null && grammar.isPlain && grammar.startSymbol !is null
    && grammar.ruleOf(grammar.startSymbol) !is null)
{
    return canonicalGrammar(grammar, null);
}

public string canonical(HyperGrammar grammar)
in (grammar !is null && grammar.grammar.isPlain && grammar.startSymbol !is null
    && grammar.grammar.ruleOf(grammar.startSymbol) !is null)
{
    return canonicalGrammar(grammar.grammar, grammar);
}

private string canonicalGrammar(Grammar grammar, HyperGrammar hyper)
{
    import std.range : chain;

    string[] declarations = null;
    string[] startLines = null;
    string[] otherLines = null;

    foreach (root; grammar.starredNonterminals.byKey)
        declarations ~= format!"lexical %s"(root);
    foreach (nonterminal; grammar.nonterminals)
        if (grammar.ruleOf(nonterminal) is null)
            declarations ~= format!"nonterminal %s"(nonterminal);
    foreach (rule; grammar.rules)
    {
        const name = rule.lhs.nonterminal.toString;
        auto lhs = cast(HyperLhsNode) rule.lhs;

        if (hyper !is null && lhs !is null && lhs.signature !is null && !lhs.signature.isEmpty)
            declarations ~= format!"signature %s %s"(name, lhs.signature);

        string[] lines = null;

        foreach (alternative; rule.alternatives)
            lines ~= prettyAlternative(hyper, alternative);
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

private string prettyAlternative(HyperGrammar grammar, Alternative alternative)
{
    auto lhs = cast(HyperLhsNode) alternative.lhs;
    string line = alternative.lhs.nonterminal.toString;

    if (grammar !is null && lhs !is null)
        line ~= prettyParams(grammar, lhs.params);
    line ~= ":";
    foreach (node; alternative.rhs)
    {
        auto symbol = cast(SymbolNode) node;

        assert(symbol !is null);
        line ~= format!" %s"(prettySymbol(symbol));
        if (grammar !is null)
            if (auto hyper = cast(HyperSymbolNode) symbol)
                line ~= prettyParams(grammar, hyper.params);
    }
    return line;
}

private string prettyParams(HyperGrammar grammar, Params params)
{
    if (params is null)
        return "";

    string[] values;

    foreach (term; grammar.terms(params.key))
        values ~= quoteAffix(prettyTerm(term));
    return format!" <%s>"(values.join(", "));
}

private string prettyTerm(Term term)
{
    if (auto variable = cast(Variable) term)
        return variable.toString;

    auto composite = cast(Composite) term;

    assert(composite !is null);

    string result;
    size_t childIndex = 0;

    foreach (node; composite.alternative.rhs)
    {
        auto symbol = cast(SymbolNode) node;

        assert(symbol !is null);
        if (cast(Terminal) symbol.symbol !is null)
            result ~= terminalValue(symbol.symbol.toString);
        else
            result ~= prettyTerm(composite.terms[childIndex++]);
    }
    assert(childIndex == composite.terms.length);
    return result;
}

private string quoteAffix(string value)
{
    import std.json : JSONValue;

    return JSONValue(value).toString;
}

private string terminalValue(string spelling)
{
    import std.conv : to;

    if (spelling.length < 2 || (spelling[0] != '\'' && spelling[0] != '"' && spelling[0] != '`')
        || spelling[$ - 1] != spelling[0])
        return spelling;

    const contents = spelling[1 .. $ - 1];

    if (spelling[0] == '`')
        return contents;

    string result;

    for (size_t index = 0; index < contents.length; ++index)
    {
        if (contents[index] != '\\')
            result ~= contents[index];
        else
        {
            ++index;
            assert(index < contents.length);
            switch (contents[index])
            {
                case 'n':
                    result ~= '\n';
                    break;
                case 'r':
                    result ~= '\r';
                    break;
                case 't':
                    result ~= '\t';
                    break;
                case 'b':
                    result ~= '\b';
                    break;
                case 'f':
                    result ~= '\f';
                    break;
                case 'v':
                    result ~= '\v';
                    break;
                case 'a':
                    result ~= '\a';
                    break;
                case '0':
                    result ~= '\0';
                    break;
                case 'x':
                    result ~= cast(char) escapedNumber(contents, index, 2);
                    break;
                case 'u':
                    result ~= (cast(dchar) escapedNumber(contents, index, 4)).to!string;
                    break;
                case 'U':
                    result ~= (cast(dchar) escapedNumber(contents, index, 8)).to!string;
                    break;
                default:
                    result ~= contents[index];
                    break;
            }
        }
    }
    return result;
}

private uint escapedNumber(string contents, ref size_t index, size_t digits)
{
    import std.conv : to;

    assert(index + digits < contents.length);

    const codePoint = contents[index + 1 .. index + 1 + digits].to!uint(16);

    index += digits;
    return codePoint;
}

private string prettySymbol(SymbolNode symbol)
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
