module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.Terminal : Terminal;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.format : format;
import std.stdio : File;

/** Emits recursive-descent procedures that construct evaluator-compatible rule records. */
public string generateParser(Grammar grammar, Analysis analysis, string directory, int hyperArityMask)
in (grammar.isPlain && analysis.valid)
{
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.path : buildPath;

    const name = grammar.startSymbol.toString;
    const fileName = buildPath(directory, format!"%s.d"(name));
    enum fixName = "standaloneell1.fix.d";
    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(name);
    includeFix(fix, output, '$', fixName);
    output.write(name);
    includeFix(fix, output, '$', fixName);
    output.write(name);
    includeFix(fix, output, '$', fixName);
    output.write(grammar.startSymbol.index);
    includeFix(fix, output, '$', fixName);
    output.write(hyperArityMask);
    includeFix(fix, output, '$', fixName);
    foreach (rule; grammar.rules)
        if (!analysis.isPredicate(rule.lhs.nonterminal))
            writeRule(output, rule, analysis);
    includeFix(fix, output, '$', fixName);
    return fileName;
}

private void writeRule(File output, Rule rule, Analysis analysis)
{
    output.writefln!"SyntaxTreeNode parse%s() {"(rule.lhs.nonterminal.index);
    output.writeln("    const position = S.Pos;\n    SyntaxTreeNode[] children;\n    switch (token) {");
    foreach (index, alternative; rule.alternatives)
    {
        const director = analysis.director(alternative);
        if (director.length == 0)
            continue;
        output.writefln!"    case %(%s, %):"(director);
        foreach (node; alternative.rhs)
            writeOccurrence(output, node, analysis);
        output.writefln!"        return ruleNode(%s, children, position);"(index + 1);
    }
    output.writeln("    default: fail();\n    }\n}");
}

private void writeOccurrence(File output, Node node, Analysis analysis)
{
    auto occurrence = cast(SymbolNode) node;
    assert(occurrence !is null);
    if (auto terminal = cast(Terminal) occurrence.symbol)
        output.writefln!"        consume(%s);"(terminal.index + 3);
    else
    {
        auto nonterminal = cast(Nonterminal) occurrence.symbol;
        assert(nonterminal !is null);
        if (!analysis.isPredicate(nonterminal))
            output.writefln!"        children ~= parse%s();"(nonterminal.index);
    }
}
