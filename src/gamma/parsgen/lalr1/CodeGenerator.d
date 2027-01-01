module gamma.parsgen.lalr1.CodeGenerator;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.output.FixWriter : includeFix;
import gamma.output.SourceWriter : indent;
import gamma.parsgen.lalr1.OrderedLR1Tables : OrderedLR1Tables;
import gamma.parsgen.lalr1.ParserGrammarBuilder : ParserGrammar;
import io : Input;
import std.format : format;
import std.path : buildPath;
import std.stdio : File;
import std.string : outdent, stripLeft;

public string[] generateCode(HyperGrammar hyperGrammar, OrderedLR1Tables parserTables,
    ParserGrammar parserGrammar, string outputDirectory, int hyperArityMask)
in (hyperGrammar.grammar.isPlain)
{
    const writerFileName = generateSyntaxTreeWriterModule(hyperGrammar, outputDirectory);

    return generateLR1Modules(parserTables, parserGrammar, outputDirectory, hyperArityMask)
        ~ writerFileName;
}

private string[] generateLR1Modules(OrderedLR1Tables parserTables, ParserGrammar parserGrammar,
    string outputDirectory, int hyperArityMask)
{
    import gamma.parsgen.lalr1.LR1TablesWriter : createTables, writeModule;

    const fileName = buildPath(outputDirectory, "Parser.d");
    enum tablesModuleName = "LRTables";
    const tablesFileName = buildPath(outputDirectory, "LRTables.d");
    const terminalTokenMap = format!"[%(%s, %)]"(parserGrammar.terminalToParserToken);
    const lexicalTokenMap = format!"[%(%s, %)]"(parserGrammar.lexicalNonterminalToParserToken);
    enum fixName = "lr1parser.fix.d";
    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(terminalTokenMap);
    includeFix(fix, output, '$', fixName);
    output.write(lexicalTokenMap);
    includeFix(fix, output, '$', fixName);
    output.write(hyperArityMask);
    includeFix(fix, output, '$', fixName);
    output.close;

    auto tables = parserTables.createTables(parserGrammar.terminals, parserGrammar.nonterminals);

    tablesFileName.writeModule(tablesModuleName, tables);

    return [fileName, tablesFileName];
}

private string generateSyntaxTreeWriterModule(HyperGrammar hyperGrammar, string outputDirectory)
{
    const fileName = buildPath(outputDirectory, "SyntaxTreeWriter.d");
    const startWriter = syntaxTreeWriterFunctionName(hyperGrammar.startSymbol.index);
    enum fixName = "syntaxtreewriter.fix.d";
    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(startWriter);
    includeFix(fix, output, '$', fixName);
    output.write(syntaxTreeWriterFunctions(hyperGrammar));
    includeFix(fix, output, '$', fixName);
    output.close;

    return fileName;
}

private string syntaxTreeWriterFunctions(HyperGrammar hyperGrammar)
{
    import gamma.grammar.Nonterminal : Nonterminal;
    import gamma.grammar.SymbolNode : SymbolNode;
    import gamma.grammar.Terminal : Terminal;
    import std.array : appender;
    import std.range : empty;

    auto result = appender!string;

    foreach (rule; hyperGrammar.grammar.rules)
    {
        const nonterminal = rule.lhs.nonterminal;
        const writerFunction = syntaxTreeWriterFunctionName(nonterminal.index);

        result ~= format!(`
            private size_t %s(ref Appender!string writer, const long address)
            {
                switch (tree()[address])
                {
            `.outdent.stripLeft)(writerFunction).indent!4;
        foreach (alternativeIndex; 0 .. rule.alternatives.length)
        {
            const alternativeWriter = syntaxTreeWriterAlternativeFunctionName(nonterminal.index,
                alternativeIndex + 1);

            result ~= format!(`
                case %s:
                    return %s(writer, address);
                `.outdent.stripLeft)(alternativeIndex + 1, alternativeWriter).indent!8;
        }
        result ~= `
            default:
                assert(false, "unknown syntax-tree alternative");
            }
            `.outdent.stripLeft.indent!8;
        result ~= `
            }

            `.outdent.stripLeft.indent!4;

        foreach (alternativeIndex, alternative; rule.alternatives)
        {
            const alternativeWriter = syntaxTreeWriterAlternativeFunctionName(nonterminal.index,
                alternativeIndex + 1);

            result ~= format!(`
                private size_t %s(ref Appender!string writer, const long address)
                {
                    const nodeNumber = this.nextNode++;
                    writer.put(format!"  n%%s [label=\"%%s\"];\n"(nodeNumber, escape(%s)));
                    size_t childOffset = 1;
                `.outdent.stripLeft)(alternativeWriter, stringLiteral(nonterminal.toString))
                .indent!4;

            if (alternative.rhs.empty)
            {
                result ~= `
                    const childNumber = this.nextNode++;
                    writer.put(format!"  n%s [label=\"ε\"];\n"(childNumber));
                    writer.put(format!"  n%s -> n%s;\n"(nodeNumber, childNumber));
                    `.outdent.stripLeft.indent!8;
            }

            foreach (node; alternative.rhs)
            {
                auto symbolNode = cast(SymbolNode) node;

                assert(symbolNode !is null);
                result ~= `
                    {
                    `.outdent.stripLeft.indent!8;
                if (auto terminal = cast(Terminal) symbolNode.symbol)
                {
                    result ~= format!(`
                        const childNumber = this.nextNode++;
                        writer.put(format!"  n%%s [label=\"%%s\"];\n"(childNumber, escape(%s)));
                        writer.put(format!"  n%%s -> n%%s;\n"(nodeNumber, childNumber));
                        `.outdent.stripLeft)(stringLiteral(terminal.toString)).indent!8;
                }
                else
                {
                    const childNonterminal = cast(Nonterminal) symbolNode.symbol;

                    assert(childNonterminal !is null);
                    result ~= format!(`
                        const childNumber = %s(writer, tree()[address + childOffset]);
                        ++childOffset;
                        writer.put(format!"  n%%s -> n%%s;\n"(nodeNumber, childNumber));
                        `.outdent.stripLeft)(
                        syntaxTreeWriterFunctionName(childNonterminal.index)).indent!8;
                }
                result ~= `
                    }
                    `.outdent.stripLeft.indent!8;
            }
            result ~= `
                return nodeNumber;
                `.outdent.stripLeft.indent!8;
            result ~= `
                }

                `.outdent.stripLeft.indent!4;
        }
    }
    return result.data;
}

private string syntaxTreeWriterFunctionName(size_t nonterminalIndex)
{
    return format!"writeRule%s"(nonterminalIndex);
}

private string syntaxTreeWriterAlternativeFunctionName(size_t nonterminalIndex, size_t alternativeNumber)
{
    return format!"%sAlternative%s"(syntaxTreeWriterFunctionName(nonterminalIndex), alternativeNumber);
}

private int[] terminalToParserToken(ParserGrammar parserGrammar)
{
    int[] result;

    foreach (parserTerminal, terminal; parserGrammar.terminals)
    {
        if (terminal.index >= result.length)
        {
            const oldLength = result.length;

            result.length = terminal.index + 1;
            result[oldLength .. $] = -1;
        }
        result[terminal.index] = cast(int) parserTerminal.index;
    }
    return result;
}

private int[] lexicalNonterminalToParserToken(ParserGrammar parserGrammar)
{
    int[] result = null;

    foreach (parserTerminal, nonterminal; parserGrammar.lexicalTerminals)
    {
        if (nonterminal.index >= result.length)
        {
            const oldLength = result.length;

            result.length = nonterminal.index + 1;
            result[oldLength .. $] = -1;
        }
        result[nonterminal.index] = cast(int) parserTerminal.index;
    }
    return result;
}

private string stringLiteral(const string text)
{
    import std.string : translate;

    return format!`"%s"`(text.translate(['\\': `\\`, '"': `\"`]));

}
