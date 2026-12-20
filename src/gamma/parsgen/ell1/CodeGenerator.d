module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.Option : Option;
import gamma.grammar.hyper.Repetition : Repetition;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.parsgen.ell1.Analysis : Analysis;
import gamma.parsgen.ell1.Recovery : Recovery;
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
    auto recovery = new Recovery(grammar, analysis);

    foreach (nonterminal; grammar.nonterminals)
        if (analysis.body(nonterminal) !is null && !analysis.isPredicate(nonterminal))
            writeRule(output, nonterminal, analysis, recovery);
    includeFix(fix, output, '$', fixName);
    return fileName;
}

private void writeRule(File output, Nonterminal nonterminal, Analysis analysis, Recovery recovery)
{
    auto rule = analysis.body(nonterminal);
    auto operator = analysis.operatorOf(nonterminal);
    const repetition = cast(Repetition) operator !is null;
    const option = cast(Option) operator !is null;
    const exit = operator is null ? null : analysis.exitDirector(operator);
    const conditional = repetition || option;

    output.writefln!"SyntaxTreeNode parse%s() {"(nonterminal.index);
    if (repetition)
        output.writeln("    RepetitionFrame[] frames;");
    if (!conditional && rule.alternatives.length == 1)
    {
        writeAlternative(output, nonterminal, 0, analysis, recovery);
        output.writeln("}");
        return;
    }
    output.writeln("    iterations: while (true) {");
    if (option && exit.length != 0)
        output.writefln!"    if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, S.Pos);"(exit,
            rule.alternatives.length + 1);
    output.writeln("    switch (token) {");
    foreach (index, alternative; rule.alternatives)
    {
        const director = analysis.director(alternative);

        if (director.length == 0)
            continue;
        output.writefln!"    case %(%s, %): {"(director);
        writeAlternative(output, nonterminal, index, analysis, recovery);
        output.writeln("    }");
    }
    if (repetition && exit.length != 0)
        output.writefln!"    case %(%s, %): break iterations;"(exit);
    writeRecovery(output, nonterminal, conditional, recovery, analysis);
    output.writeln("    }\n    }");
    if (repetition)
    {
        output.writefln!"    auto result = ruleNode(%s, null, S.Pos);"(rule.alternatives.length + 1);
        output.writeln("    foreach_reverse (frame; frames) {");
        output.writeln("        result = ruleNode(frame.alternative, frame.children ~ result, frame.position);");
        output.writeln("    }\n    return result;");
    }
    else
        output.writeln("    assert(0);");
    output.writeln("}");
}

private void writeRecovery(File output, Nonterminal nonterminal, bool conditional, Recovery recovery, Analysis analysis)
{
    output.writeln("    default: {\n        if (repairMode) {");
    if (cast(Repetition) analysis.operatorOf(nonterminal))
        output.writeln("            break iterations;");
    else if (conditional)
        output.writefln!"            return ruleNode(%s, null, S.Pos);"(
            analysis.body(nonterminal).alternatives.length + 1);
    else
    {
        auto alternative = recovery.defaultAlternative(nonterminal);
        const director = analysis.director(alternative);

        if (director.length != 0)
            output.writefln!"            goto case %s;"(director[0]);
        else
            output.writeln("            assert(0);");
    }
    output.writeln("        }");
    output.writefln!"        recover([%(%s, %)], [%(%s, %)]);"(recovery.expected(nonterminal),
        recovery.synchronization(nonterminal));
    output.writeln("        continue iterations;\n    }");
}

private void writeAlternative(File output, Nonterminal nonterminal, size_t index, Analysis analysis, Recovery recovery)
{
    output.writeln("        const position = S.Pos;\n        SyntaxTreeNode[] children;");
    foreach (node; analysis.body(nonterminal).alternatives[index].rhs)
        writeOccurrence(output, nonterminal, node, analysis, recovery);
    if (cast(Repetition) analysis.operatorOf(nonterminal))
    {
        output.writefln!"        frames ~= RepetitionFrame(%s, children, position);"(index + 1);
        output.writeln("        continue iterations;");
    }
    else
        output.writefln!"        return ruleNode(%s, children, position);"(index + 1);
}

private void writeOccurrence(File output, Nonterminal lhs, Node node, Analysis analysis, Recovery recovery)
{
    auto symbol = analysis.symbolOf(node);
    const synchronization = recovery.synchronization(node);

    if (auto terminal = cast(Terminal) symbol)
        output.writefln!"        consume(%s, [%(%s, %)]);"(terminal.index + 3, synchronization);
    else if (!analysis.isPredicate(symbol))
    {
        auto nonterminal = cast(Nonterminal) symbol;

        assert(nonterminal !is null);
        writeCall(output, lhs, nonterminal, synchronization, analysis, recovery);
    }
}

private void writeCall(File output, Nonterminal lhs, Nonterminal nonterminal, const int[] synchronization,
    Analysis analysis, Recovery recovery)
{
    const boundary = analysis.crossesLexicalBoundary(lhs, nonterminal);
    const named = !recovery.isAnonymous(nonterminal);

    if (named)
        output.writefln!"        recoveryStack ~= cast(const(int)[]) [%(%s, %)];"(synchronization);
    if (boundary)
        output.writeln("        S.Get = &S.Get3;");
    output.writefln!"        children ~= parse%s();"(nonterminal.index);
    if (boundary)
    {
        output.writeln("        if (token == 2) advance();");
        output.writeln("        S.Get = &S.Get2;");
    }
    if (named)
        output.writeln("        recoveryStack.length--;");
}
