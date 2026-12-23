module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : firstUserToken;
import gamma.parsgen.ell1.Analysis : Analysis;
import gamma.parsgen.ell1.Recovery : Recovery;
import std.bitmanip : BitArray;
import std.range : empty, front;
import std.stdio : File;

/**
 * Emits recursive-descent procedures that construct evaluator-compatible rule records.
 */
public string[] generateCode(LoweredGrammar grammar, Analysis analysis, string outputDirectory,
    int hyperArityMask)
in (analysis.valid)
{
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.path : buildPath;

    const fileName = buildPath(outputDirectory, "Parser.d");

    enum fixName = "ell1parser.fix.d";

    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(grammar.startSymbol.index);
    includeFix(fix, output, '$', fixName);
    output.write(hyperArityMask);
    includeFix(fix, output, '$', fixName);

    auto emitter = Emitter(output, grammar, analysis, new Recovery(grammar, analysis));

    foreach (nonterminal; grammar.nonterminals)
        if (analysis.isGenerated(nonterminal))
            emitter.writeRule(nonterminal);
    includeFix(fix, output, '$', fixName);
    return [fileName];
}

private struct Emitter
{
    File output;
    LoweredGrammar grammar;
    Analysis analysis;
    Recovery recovery;

    void writeRule(Nonterminal nonterminal)
    {
        auto rule = grammar.ruleOf(nonterminal);
        auto restoredRule = grammar.restoredRule(rule);

        output.writefln!"SyntaxTreeNode parse%s() {"(nonterminal.index);
        if (restoredRule.repeats)
            output.writeln("    RepetitionFrame[] frames;");
        if (!restoredRule.hasExit && rule.alternatives.length == 1)
        {
            writeAlternative(nonterminal, 0);
            output.writeln("}");
            return;
        }
        writeDecisions(nonterminal);
        if (restoredRule.repeats)
        {
            output.writefln!"    auto result = ruleNode(%s, null, S.Pos);"(rule.alternatives.length);
            output.writeln("    foreach_reverse (frame; frames) {");
            output.writeln("        result = ruleNode(frame.alternative, frame.children ~ result, frame.position);");
            output.writeln("    }\n    return result;");
        }
        else
            output.writeln("    assert(0);");
        output.writeln("}");
    }

    void writeDecisions(Nonterminal nonterminal)
    {
        auto rule = grammar.ruleOf(nonterminal);
        auto restoredRule = grammar.restoredRule(rule);
        const exit = analysis.exitDirector(nonterminal);

        output.writeln("    iterations: while (true) {");
        if (restoredRule.hasExit && !restoredRule.repeats && !exit.bitsSet.empty)
            output.writefln!"    if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, S.Pos);"(exit.bitsSet,
                rule.alternatives.length);
        output.writeln("    switch (token) {");
        foreach (alternativeIndex, alternative; restoredRule.entryAlternatives)
        {
            const director = analysis.director(alternative);

            if (director.bitsSet.empty)
                continue;
            output.writefln!"    case %(%s, %): {"(director.bitsSet);
            writeAlternative(nonterminal, alternativeIndex);
            output.writeln("    }");
        }
        if (restoredRule.repeats && !exit.bitsSet.empty)
            output.writefln!"    case %(%s, %): break iterations;"(exit.bitsSet);
        writeRecovery(nonterminal);
        output.writeln("    }\n    }");
    }

    void writeRecovery(Nonterminal nonterminal)
    {
        auto rule = grammar.ruleOf(nonterminal);
        auto restoredRule = grammar.restoredRule(rule);

        output.writeln("    default: {\n        if (repairMode) {");
        if (restoredRule.repeats)
            output.writeln("            break iterations;");
        else if (restoredRule.hasExit)
            output.writefln!"            return ruleNode(%s, null, S.Pos);"(
                rule.alternatives.length);
        else
        {
            auto alternative = recovery.defaultAlternative(nonterminal);
            const director = analysis.director(alternative);

            if (!director.bitsSet.empty)
                output.writefln!"            goto case %s;"(director.bitsSet.front);
            else
                output.writeln("            assert(0);");
        }
        output.writeln("        }");
        output.writefln!"        recover([%(%s, %)], [%(%s, %)]);"(recovery.expected(nonterminal).bitsSet,
            recovery.synchronization(nonterminal).bitsSet);
        output.writeln("        continue iterations;\n    }");
    }

    void writeAlternative(Nonterminal nonterminal, size_t alternativeIndex)
    {
        auto rule = grammar.ruleOf(nonterminal);
        auto restoredRule = grammar.restoredRule(rule);

        output.writeln("        const position = S.Pos;\n        SyntaxTreeNode[] children;");
        foreach (node; restoredRule.bodyNodes(rule.alternatives[alternativeIndex]))
            writeOccurrence(nonterminal, node);
        if (restoredRule.repeats)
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
            output.writefln!"        consume(%s, [%(%s, %)]);"(terminal.index + firstUserToken,
                synchronization.bitsSet);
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

    void writeCall(Nonterminal lhs, Nonterminal nonterminal, const BitArray synchronization)
    {
        const boundary = analysis.crossesLexicalBoundary(lhs, nonterminal);
        const named = !recovery.isAnonymous(nonterminal);

        if (named)
            output.writefln!"        recoveryStack ~= cast(const(int)[]) [%(%s, %)];"(synchronization.bitsSet);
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
