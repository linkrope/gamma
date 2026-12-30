module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : firstUserToken;
import gamma.parsgen.ell1.ParserAnalysis : generateParser, ParserAnalysis;
import gamma.parsgen.ell1.ParserModel : ParserModel;
import gamma.parsgen.ell1.Recovery : Recovery;
import std.bitmanip : BitArray;
import std.range : empty, front;
import std.stdio : File;
import std.typecons : Flag;

/**
 * Emits recursive-descent procedures that construct evaluator-compatible rule records.
 */
public string[] generateCode(HyperGrammar hyperGrammar, string outputDirectory, int hyperArityMask,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
{
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.path : buildPath;

    auto grammar = hyperGrammar.grammar;
    auto analysis = generateParser(grammar, hyperGrammar.plainHyperGrammar.grammar, parsesLexicalNonterminals);
    auto parserModel = analysis.model;
    const fileName = buildPath(outputDirectory, "Parser.d");

    enum fixName = "ell1parser.fix.d";

    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(grammar.startSymbol.index);
    includeFix(fix, output, '$', fixName);
    output.write(hyperArityMask);
    includeFix(fix, output, '$', fixName);

    auto emitter = Emitter(output, parserModel, analysis, new Recovery(analysis));

    foreach (nonterminal; grammar.nonterminals)
        if (parserModel.ruleOf(nonterminal) !is null && !parserModel.isPredicate(nonterminal)
            && !parserModel.isUseless(nonterminal))
            emitter.writeRule(nonterminal);
    includeFix(fix, output, '$', fixName);
    return [fileName];
}

private struct Emitter
{
    File output;
    ParserModel parserModel;
    ParserAnalysis analysis;
    Recovery recovery;

    void writeRule(Nonterminal nonterminal)
    {
        auto rule = parserModel.ruleOf(nonterminal);

        output.writefln!"SyntaxTreeNode parse%s() {"(nonterminal.index);
        if (parserModel.isRepetition(nonterminal))
            output.writeln("    RepetitionFrame[] frames;");
        if (!parserModel.isOption(nonterminal) && !parserModel.isRepetition(nonterminal)
            && rule.alternatives.length == 1)
        {
            writeAlternative(nonterminal, 0);
            output.writeln("}");
            return;
        }
        writeDecisions(nonterminal);
        if (parserModel.isRepetition(nonterminal))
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

    void writeDecisions(Nonterminal nonterminal)
    {
        auto rule = parserModel.ruleOf(nonterminal);
        const exitSet = parserModel.exitSet(nonterminal);

        output.writeln("    iterations: while (true) {");
        if (parserModel.isOption(nonterminal) && !exitSet.bitsSet.empty)
            output.writefln!"    if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, S.Pos);"(
                exitSet.bitsSet, rule.alternatives.length + 1);
        output.writeln("    switch (token) {");
        foreach (alternativeIndex, alternative; rule.alternatives)
        {
            const directorSet = parserModel.directorSet(alternative);

            if (directorSet.bitsSet.empty)
                continue;
            output.writefln!"    case %(%s, %): {"(directorSet.bitsSet);
            writeAlternative(nonterminal, alternativeIndex);
            output.writeln("    }");
        }
        if (parserModel.isRepetition(nonterminal) && !exitSet.bitsSet.empty)
            output.writefln!"    case %(%s, %): break iterations;"(exitSet.bitsSet);
        writeRecovery(nonterminal);
        output.writeln("    }\n    }");
    }

    void writeRecovery(Nonterminal nonterminal)
    {
        auto rule = parserModel.ruleOf(nonterminal);

        output.writeln("    default: {\n        if (repairMode) {");
        if (parserModel.isRepetition(nonterminal))
            output.writeln("            break iterations;");
        else if (parserModel.isOption(nonterminal))
            output.writefln!"            return ruleNode(%s, null, S.Pos);"(
                rule.alternatives.length + 1);
        else
        {
            auto alternative = recovery.defaultAlternative(nonterminal);
            const directorSet = parserModel.directorSet(alternative);

            if (!directorSet.bitsSet.empty)
                output.writefln!"            goto case %s;"(directorSet.bitsSet.front);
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
        auto rule = parserModel.ruleOf(nonterminal);

        output.writeln("        const position = S.Pos;\n        SyntaxTreeNode[] children;");
        foreach (node; rule.alternatives[alternativeIndex].rhs)
            writeOccurrence(nonterminal, node);
        if (parserModel.isRepetition(nonterminal))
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
        auto symbol = parserModel.symbolOf(node);
        const synchronization = recovery.synchronization(node);

        if (auto terminal = cast(Terminal) symbol)
            output.writefln!"        consume(%s, [%(%s, %)]);"(terminal.index + firstUserToken,
                synchronization.bitsSet);
        else if (!parserModel.isPredicate(symbol))
        {
            auto nonterminal = cast(Nonterminal) symbol;

            assert(nonterminal !is null);
            if (parserModel.ruleOf(nonterminal) !is null && !parserModel.isUseless(nonterminal))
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
