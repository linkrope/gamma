module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : firstUserToken;
import gamma.output.ParserOutputOptions : ParserOutputOptions;
import gamma.parsgen.ell1.Analysis : Analysis;
import gamma.parsgen.ell1.Recovery : Recovery;
import std.bitmanip : BitArray;
import std.format : format;
import std.range : empty, front;
import std.stdio : File;

/** Emits recursive-descent procedures that construct evaluator-compatible rule records. */
public string[] generateCode(LoweredGrammar grammar, Analysis analysis, const ParserOutputOptions options)
in (analysis.valid)
{
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.path : buildPath;

    const fileName = buildPath(options.directory, format!"%s.d"(options.compilerModuleName));

    enum fixName = "ell1parser.fix.d";

    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(options.compilerModuleName);
    includeFix(fix, output, '$', fixName);
    output.write(options.lexerModuleName);
    includeFix(fix, output, '$', fixName);
    output.write(options.evaluatorModuleName);
    includeFix(fix, output, '$', fixName);
    output.write(grammar.startSymbol.index);
    includeFix(fix, output, '$', fixName);
    output.write(options.hyperArityMask);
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
        auto body = grammar.body(rule);

        output.writefln!"SyntaxTreeNode parse%s() {"(nonterminal.index);
        if (body.repeats)
            output.writeln("    RepetitionFrame[] frames;");
        if (!body.hasExit && rule.alternatives.length == 1)
        {
            writeAlternative(nonterminal, 0);
            output.writeln("}");
            return;
        }
        writeDecisions(nonterminal);
        if (body.repeats)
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
        auto body = grammar.body(rule);
        const exit = analysis.exitDirector(nonterminal);

        output.writeln("    iterations: while (true) {");
        if (body.hasExit && !body.repeats && !exit.bitsSet.empty)
            output.writefln!"    if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, S.Pos);"(exit.bitsSet,
                rule.alternatives.length);
        output.writeln("    switch (token) {");
        foreach (alternativeIndex, alternative; body.alternatives)
        {
            const director = analysis.director(alternative);

            if (director.bitsSet.empty)
                continue;
            output.writefln!"    case %(%s, %): {"(director.bitsSet);
            writeAlternative(nonterminal, alternativeIndex);
            output.writeln("    }");
        }
        if (body.repeats && !exit.bitsSet.empty)
            output.writefln!"    case %(%s, %): break iterations;"(exit.bitsSet);
        writeRecovery(nonterminal);
        output.writeln("    }\n    }");
    }

    void writeRecovery(Nonterminal nonterminal)
    {
        auto rule = grammar.ruleOf(nonterminal);
        auto body = grammar.body(rule);

        output.writeln("    default: {\n        if (repairMode) {");
        if (body.repeats)
            output.writeln("            break iterations;");
        else if (body.hasExit)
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
        auto body = grammar.body(rule);

        output.writeln("        const position = S.Pos;\n        SyntaxTreeNode[] children;");
        foreach (node; body.rhs(rule.alternatives[alternativeIndex]))
            writeOccurrence(nonterminal, node);
        if (body.repeats)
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
