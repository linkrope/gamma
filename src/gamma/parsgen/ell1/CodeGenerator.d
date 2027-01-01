module gamma.parsgen.ell1.CodeGenerator;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Terminal : Terminal;
import gamma.lexgen.Token : firstUserToken;
import gamma.output.SourceWriter : indent;
import gamma.parsgen.ell1.ParserModel : generateParser, ParserModel;
import gamma.parsgen.ell1.Recovery : Recovery;
import std.format : format;
import std.range : empty, front;
import std.stdio : File;
import std.string : outdent, strip;
import std.typecons : Flag;

/**
 * Emits recursive-descent procedures that build the syntax tree.
 */
public string[] generateCode(HyperGrammar hyperGrammar, string outputDirectory, int hyperArityMask,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
{
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.path : buildPath;

    auto grammar = hyperGrammar.grammar;
    auto model = generateParser(grammar, hyperGrammar.plainHyperGrammar.grammar, parsesLexicalNonterminals);
    const fileName = buildPath(outputDirectory, "Parser.d");

    enum fixName = "ell1parser.fix.d";

    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(grammar.startSymbol.index);
    includeFix(fix, output, '$', fixName);
    output.write(hyperArityMask);
    includeFix(fix, output, '$', fixName);

    with (Emitter(output, model, new Recovery(model)))
        foreach (nonterminal; grammar.nonterminals)
            if (parserModel.ruleOf(nonterminal) !is null
                && !parserModel.properties.isPredicate(nonterminal)
                && !parserModel.properties.isUseless(nonterminal))
                writeRule(nonterminal);

    includeFix(fix, output, '$', fixName);

    return [fileName];
}

private struct Emitter
{
    File output;

    ParserModel parserModel;

    Recovery recovery;

    void writeRule(Nonterminal nonterminal)
    {
        auto rule = parserModel.ruleOf(nonterminal);

        output.writeln(format!"SyntaxTreeNode parse%s() {"(nonterminal.index));
        if (parserModel.isRepetition(nonterminal))
            output.writeln("RepetitionFrame[] frames;".indent!4);

        if (!parserModel.isOption(nonterminal) && !parserModel.isRepetition(nonterminal)
            && rule.alternatives.length == 1)
        {
            writeAlternative!4(nonterminal, 0);
            output.writeln("}");
            return;
        }

        writeDecisions(nonterminal);
        if (parserModel.isRepetition(nonterminal))
        {
            output.writeln(format!(`
                auto result = ruleNode(%s, null, S.Pos);
                foreach_reverse (frame; frames) {
                    result = ruleNode(frame.alternative, frame.children ~ result, frame.position);
                }
                return result;
                `.outdent.strip)(rule.alternatives.length + 1).indent!4);
        }
        else
            output.writeln("assert(0);".indent!4);
        output.writeln("}");
    }

    void writeDecisions(Nonterminal nonterminal)
    {
        auto rule = parserModel.ruleOf(nonterminal);
        const exitSet = parserModel.exitSet(nonterminal);

        output.writeln("iterations: while (true) {".indent!4);
        if (parserModel.isOption(nonterminal) && !exitSet.bitsSet.empty)
            output.writeln(format!"if ([%(%s, %)].canFind(token)) return ruleNode(%s, null, S.Pos);"(
                    exitSet.bitsSet, rule.alternatives.length + 1).indent!8);
        output.writeln("switch (token) {".indent!8);
        foreach (alternativeIndex, alternative; rule.alternatives)
        {
            const directorSet = parserModel.directorSet(alternative);

            if (directorSet.bitsSet.empty)
                continue;
            output.writeln(format!"case %(%s, %): {"(directorSet.bitsSet).indent!8);
            writeAlternative!12(nonterminal, alternativeIndex);
            output.writeln("}".indent!8);
        }
        if (parserModel.isRepetition(nonterminal) && !exitSet.bitsSet.empty)
            output.writeln(format!"case %(%s, %): break iterations;"(exitSet.bitsSet).indent!8);
        writeRecovery(nonterminal);
        output.writeln("}".indent!8);
        output.writeln("}".indent!4);
    }

    void writeRecovery(Nonterminal nonterminal)
    {
        auto rule = parserModel.ruleOf(nonterminal);
        string repair = "assert(0);";

        if (parserModel.isRepetition(nonterminal))
            repair = "break iterations;";
        else if (parserModel.isOption(nonterminal))
            repair = format!"return ruleNode(%s, null, S.Pos);"(rule.alternatives.length + 1);
        else
        {
            auto alternative = recovery.defaultAlternative(nonterminal);
            const directorSet = parserModel.directorSet(alternative);

            if (!directorSet.bitsSet.empty)
                repair = format!"goto case %s;"(directorSet.bitsSet.front);
        }
        output.writeln(format!(`
            default: {
                if (repairMode) {
                    %s
                }
                recover([%(%s, %)], [%(%s, %)]);
                continue iterations;
            }
            `.outdent.strip)(repair,
                recovery.expectedSet(nonterminal).bitsSet,
                recovery.synchronizationSet(nonterminal).bitsSet).indent!8);
    }

    void writeAlternative(size_t indentation)(Nonterminal nonterminal, size_t alternativeIndex)
    {
        auto rule = parserModel.ruleOf(nonterminal);

        output.writeln(`
            const position = S.Pos;
            SyntaxTreeNode[] children = null;
            `.outdent.strip.indent!indentation);

        foreach (node; rule.alternatives[alternativeIndex].rhs)
            writeNode!indentation(nonterminal, node);

        if (parserModel.isRepetition(nonterminal))
        {
            output.writeln(format!(`
                if (S.Pos == position) break iterations;
                frames ~= RepetitionFrame(%s, children, position);
                continue iterations;
                `.outdent.strip)(alternativeIndex + 1).indent!indentation);
        }
        else
            output.writeln(format!"return ruleNode(%s, children, position);"(alternativeIndex + 1).indent!indentation);
    }

    void writeNode(size_t indentation)(Nonterminal lhs, Node node)
    {
        auto symbol = parserModel.symbolOf(node);

        if (auto terminal = cast(Terminal) symbol)
            output.writeln(format!"consume(%s, [%(%s, %)]);"(terminal.index + firstUserToken,
                    recovery.synchronizationSet(node).bitsSet).indent!indentation);
        else if (!parserModel.properties.isPredicate(symbol))
        {
            auto nonterminal = cast(Nonterminal) symbol;

            assert(nonterminal !is null);

            if (parserModel.ruleOf(nonterminal) !is null && !parserModel.properties.isUseless(nonterminal))
                writeCall!indentation(lhs, nonterminal, node);
            else
            {
                import log : warn;

                warn!"generated compiler contains corrupt code for unproductive nonterminals";
                output.writeln(`
                    throw new Exception("runtime error: call of unproductive nonterminal!");
                    `.outdent.strip.indent!indentation);
            }
        }
    }

    void writeCall(size_t indentation)(Nonterminal lhs, Nonterminal nonterminal, Node node)
    {
        const boundary = parserModel.lexicalProperties.crossesLexicalBoundary(lhs, nonterminal);
        const named = !recovery.isAnonymous(nonterminal);

        if (named)
        {
            const synchronization = recovery.synchronizationSet(node);

            output.writeln(format!"recoveryStack ~= cast(const(int)[]) [%(%s, %)];"(
                    synchronization.bitsSet).indent!indentation);
        }
        if (boundary)
            output.writeln("S.Get = &S.Get3;".indent!indentation);
        output.writeln(format!"children ~= parse%s;"(nonterminal.index).indent!indentation);
        if (boundary)
        {
            output.writeln(`
                if (token == S.whitespace) advance;
                S.Get = &S.Get2;
                `.outdent.strip.indent!indentation);
        }
        if (named)
            output.writeln("recoveryStack.length--;".indent!indentation);
    }
}
