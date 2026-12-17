module gamma.lexgen.lalr1.CodeGenerator;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.lexgen.lalr1.LexerGrammarBuilder : LexerGrammar;
import gamma.parsgen.lalr1.LR1TablesWriter : LR1Tables;
import std.format : format;
import std.typecons : Flag;

/**
 * Writes a lexer that exposes Gamma tokens and their compact syntax-tree fragments.
 */
public auto generateLexer(HyperGrammar hyperGrammar, string outputDirectory,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
in (hyperGrammar.grammar.isPlain)
{
    import gamma.lexgen.lalr1.LexerGrammarBuilder : toLexerGrammar;
    import gamma.parsgen.lalr1.LR1TablesWriter : writeModule;
    import std.path : buildPath;
    import std.typecons : tuple;

    const compilerName = hyperGrammar.startSymbol.toString;
    const moduleName = format!"%sLexer"(compilerName);
    const tablesModuleName = format!"%sTables"(moduleName);
    const fileName = buildPath(outputDirectory, format!"%s.d"(moduleName));
    const tablesFileName = buildPath(outputDirectory, format!"%s.d"(tablesModuleName));
    auto lexerGrammar = hyperGrammar.toLexerGrammar(parsesLexicalNonterminals);

    tablesFileName.writeModule(tablesModuleName, createLexerTables(lexerGrammar));
    writeLexerModule(fileName, moduleName, tablesModuleName, lexerGrammar.terminalNames);

    return tuple!("moduleName", "fileNames")(moduleName, [fileName, tablesFileName]);
}

private LR1Tables createLexerTables(LexerGrammar lexerGrammar)
{
    import gamma.lexgen.lalr1.LexerConflictResolver : LexerConflictResolver;
    import gamma.parsgen.lalr1.LR1TablesWriter : createEmptyLexerTables, createTables;
    import gamma.parsgen.lalr1.PennelloDeRemer : generateParser;
    import gamma.runtime.lr.LR1ParserTables : LexerCandidate, LexerRule;
    import std.algorithm : map, sum;
    import std.range : empty;
    import std.typecons : Nullable;

    if (lexerGrammar.candidates.empty)
    {
        auto tables = createEmptyLexerTables;

        tables.setLexerMetadata(null, null, lexerGrammar.terminalNames, lexerGrammar.nonterminalNames);
        return tables;
    }

    auto conflictResolver = new LexerConflictResolver(lexerGrammar.grammar, lexerGrammar.tokenEnd,
        lexerGrammar.helpersByTerminal, lexerGrammar.lexicalNonterminalOwners, lexerGrammar.nonterminalNames);
    auto tables = generateParser(lexerGrammar.grammar, conflictResolver).createTables;
    const alternativeCount = lexerGrammar.grammar.rules.map!(rule => rule.alternatives.length).sum;
    auto candidates = new Nullable!LexerCandidate[alternativeCount];
    auto rules = new LexerRule[alternativeCount];

    foreach (rule; lexerGrammar.grammar.rules)
    {
        foreach (alternative; rule.alternatives)
        {
            const alternativeIndex = tables.alternativeIndex(alternative);

            if (const candidate = alternative in lexerGrammar.candidates)
                candidates[alternativeIndex] = *candidate;
            if (const lexerRule = alternative in lexerGrammar.rules)
                rules[alternativeIndex] = *lexerRule;
        }
    }
    tables.setLexerMetadata(candidates, rules, lexerGrammar.terminalNames, lexerGrammar.nonterminalNames);
    return tables;
}

private void writeLexerModule(string fileName, string moduleName, string tablesModuleName,
    const string[] terminalNames)
{
    import gamma.lexgen.lalr1.TerminalRecognizerWriter : writeTerminalRecognizer;
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.stdio : File;

    enum fixName = "lrlexer.fix.d";
    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(moduleName);
    includeFix(fix, output, '$', fixName);
    output.write(tablesModuleName);
    includeFix(fix, output, '$', fixName);
    output.writeTerminalRecognizer(terminalNames);
    includeFix(fix, output, '$', fixName);
    output.close;
}
