module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.Option : Option;
import gamma.grammar.hyper.Repetition : Repetition;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.format : format;
import std.stdio : File;

/** Emits recursive-descent procedures that construct evaluator-compatible rule records. */
public string generateParser(Grammar grammar, Analysis analysis, string directory, int hyperArityMask)
in (analysis.valid)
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
    foreach (nonterminal; grammar.nonterminals)
        if (analysis.body(nonterminal) !is null && !analysis.isPredicate(nonterminal))
            writeRule(output, nonterminal, analysis);
    includeFix(fix, output, '$', fixName);
    return fileName;
}

private void writeRule(File output, Nonterminal nonterminal, Analysis analysis)
{
    auto rule = analysis.body(nonterminal);
    auto operator = analysis.operatorOf(nonterminal);
    const repetition = cast(Repetition) operator !is null;
    const option = cast(Option) operator !is null;
    const exit = operator is null ? null : analysis.exitDirector(operator);

    output.writefln!"SyntaxTreeNode parse%s() {"(nonterminal.index);
    if (repetition)
    {
        output.writeln("    RepetitionFrame[] frames;");
        output.writeln("    iterations: while (true) {");
    }
    output.writeln("    const position = S.Pos;\n    SyntaxTreeNode[] children;");
    if (option && exit.length != 0)
        output.writefln!"    if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, position);"(exit,
            rule.alternatives.length + 1);
    output.writeln("    switch (token) {");
    foreach (index, alternative; rule.alternatives)
    {
        const director = analysis.director(alternative);
        if (director.length == 0)
            continue;
        output.writefln!"    case %(%s, %):"(director);
        foreach (node; alternative.rhs)
            writeOccurrence(output, nonterminal, node, analysis);
        if (repetition)
        {
            output.writefln!"        frames ~= RepetitionFrame(%s, children, position);"(index + 1);
            output.writeln("        continue iterations;");
        }
        else
            output.writefln!"        return ruleNode(%s, children, position);"(index + 1);
    }
    if (repetition && exit.length != 0)
        output.writefln!"    case %(%s, %): break iterations;"(exit);
    output.writeln("    default: fail();\n    }");
    if (repetition)
    {
        output.writeln("    }");
        output.writefln!"    auto result = ruleNode(%s, null, S.Pos);"(rule.alternatives.length + 1);
        output.writeln("    foreach_reverse (frame; frames) {");
        output.writeln("        result = ruleNode(frame.alternative, frame.children ~ result, frame.position);");
        output.writeln("    }\n    return result;");
    }
    output.writeln("}");
}

private void writeOccurrence(File output, Nonterminal lhs, Node node, Analysis analysis)
{
    auto symbol = analysis.symbolOf(node);

    if (auto terminal = cast(Terminal) symbol)
        output.writefln!"        consume(%s);"(terminal.index + 3);
    else
    {
        auto nonterminal = cast(Nonterminal) symbol;
        assert(nonterminal !is null);
        if (!analysis.isPredicate(nonterminal))
        {
            const boundary = analysis.crossesLexicalBoundary(lhs, nonterminal);

            if (boundary)
                output.writeln("        S.Get = &S.Get3;");
            output.writefln!"        children ~= parse%s();"(nonterminal.index);
            if (boundary)
            {
                output.writeln("        if (token == 2) S.Get(token);");
                output.writeln("        S.Get = &S.Get2;");
            }
        }
    }
}
