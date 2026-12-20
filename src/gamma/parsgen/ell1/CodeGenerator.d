module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : firstUserToken;
import gamma.parsgen.ell1.Analysis : Analysis;
import gamma.parsgen.ell1.Recovery : Recovery;
import std.format : format;
import std.range : empty, front;
import std.stdio : File;
import std.typecons : Flag, No, Yes;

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

    auto emitter = Emitter(output, analysis, new Recovery(grammar, analysis));

    foreach (nonterminal; grammar.nonterminals)
        if (analysis.isGenerated(nonterminal))
            emitter.writeRule(nonterminal);
    includeFix(fix, output, '$', fixName);
    return fileName;
}

private struct Emitter
{
    File output;
    Analysis analysis;
    Recovery recovery;

    void writeRule(Nonterminal nonterminal)
    {
        auto rule = analysis.body(nonterminal);
        auto operator = analysis.operatorOf(nonterminal);
        const repetition = operator !is null && operator.repeats;
        const option = operator !is null && operator.hasExit && !operator.repeats;
        const exit = operator is null ? null : analysis.exitDirector(operator);
        const conditional = repetition || option;

        output.writefln!"SyntaxTreeNode parse%s() {"(nonterminal.index);
        if (repetition)
            output.writeln("    RepetitionFrame[] frames;");
        if (!conditional && rule.alternatives.length == 1)
        {
            writeAlternative(nonterminal, 0);
            output.writeln("}");
            return;
        }
        writeDecisions(nonterminal, option ? Yes.option : No.option, repetition ? Yes.repetition : No.repetition, exit);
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

    void writeDecisions(Nonterminal nonterminal, Flag!"option" option, Flag!"repetition" repetition, const int[] exit)
    {
        auto rule = analysis.body(nonterminal);
        const conditional = option || repetition;

        output.writeln("    iterations: while (true) {");
        if (option && !exit.empty)
            output.writefln!"    if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, S.Pos);"(exit,
                rule.alternatives.length + 1);
        output.writeln("    switch (token) {");
        foreach (alternativeIndex, alternative; rule.alternatives)
        {
            const director = analysis.director(alternative);

            if (director.empty)
                continue;
            output.writefln!"    case %(%s, %): {"(director);
            writeAlternative(nonterminal, alternativeIndex);
            output.writeln("    }");
        }
        if (repetition && !exit.empty)
            output.writefln!"    case %(%s, %): break iterations;"(exit);
        writeRecovery(nonterminal, conditional ? Yes.conditional : No.conditional);
        output.writeln("    }\n    }");
    }

    void writeRecovery(Nonterminal nonterminal, Flag!"conditional" conditional)
    {
        output.writeln("    default: {\n        if (repairMode) {");
        if (analysis.operatorOf(nonterminal) !is null && analysis.operatorOf(nonterminal).repeats)
            output.writeln("            break iterations;");
        else if (conditional)
            output.writefln!"            return ruleNode(%s, null, S.Pos);"(
                analysis.body(nonterminal).alternatives.length + 1);
        else
        {
            auto alternative = recovery.defaultAlternative(nonterminal);
            const director = analysis.director(alternative);

            if (!director.empty)
                output.writefln!"            goto case %s;"(director.front);
            else
                output.writeln("            assert(0);");
        }
        output.writeln("        }");
        output.writefln!"        recover([%(%s, %)], [%(%s, %)]);"(recovery.expected(nonterminal),
            recovery.synchronization(nonterminal));
        output.writeln("        continue iterations;\n    }");
    }

    void writeAlternative(Nonterminal nonterminal, size_t alternativeIndex)
    {
        output.writeln("        const position = S.Pos;\n        SyntaxTreeNode[] children;");
        foreach (node; analysis.body(nonterminal).alternatives[alternativeIndex].rhs)
            writeOccurrence(nonterminal, node);
        if (analysis.operatorOf(nonterminal) !is null && analysis.operatorOf(nonterminal).repeats)
        {
            output.writeln("        if (S.Pos == position) break iterations;");
            output.writefln!"        frames ~= RepetitionFrame(%s, children, position);"(alternativeIndex + 1);
            output.writeln("        continue iterations;");
        }
        else
            output.writefln!"        return ruleNode(%s, children, position);"(alternativeIndex + 1);
    }

    void writeOccurrence(Nonterminal lhs, Node node)
    {
        auto symbol = analysis.symbolOf(node);
        const synchronization = recovery.synchronization(node);

        if (auto terminal = cast(Terminal) symbol)
            output.writefln!"        consume(%s, [%(%s, %)]);"(terminal.index + firstUserToken, synchronization);
        else if (!analysis.isPredicate(symbol))
        {
            auto nonterminal = cast(Nonterminal) symbol;

            assert(nonterminal !is null);
            if (analysis.isGenerated(nonterminal))
                writeCall(lhs, nonterminal, synchronization);
            else
            {
                import log : warn;

                warn!"generated compiler contains corrupt code for non-productive nonterminals";
                output.writeln(`        throw new Exception("runtime error: call of nonproductive nonterminal!");`);
            }
        }
    }

    void writeCall(Nonterminal lhs, Nonterminal nonterminal, const int[] synchronization)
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
            output.writeln("        if (token == S.whitespace) advance();");
            output.writeln("        S.Get = &S.Get2;");
        }
        if (named)
            output.writeln("        recoveryStack.length--;");
    }
}
