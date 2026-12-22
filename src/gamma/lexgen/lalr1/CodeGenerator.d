module gamma.lexgen.lalr1.CodeGenerator;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.lexgen.lalr1.LexerGrammarBuilder : LexerGrammar;
import gamma.parsgen.lalr1.LR1TablesWriter : LR1Tables;
import std.typecons : Flag;

/**
 * Writes a lexer that exposes Gamma tokens and their compact syntax-tree fragments.
 */
public string[] generateLexer(HyperGrammar hyperGrammar, string outputDirectory,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
in (hyperGrammar.grammar.isPlain)
{
    import gamma.lexgen.lalr1.LexerGrammarBuilder : toLexerGrammar;
    import gamma.parsgen.lalr1.LR1TablesWriter : writeModule;
    import std.path : buildPath;

    enum tablesModuleName = "LexerTables";
    const fileName = buildPath(outputDirectory, "Lexer.d");
    const tablesFileName = buildPath(outputDirectory, "LexerTables.d");
    auto lexerGrammar = hyperGrammar.toLexerGrammar(parsesLexicalNonterminals);

    tablesFileName.writeModule(tablesModuleName, createLexerTables(lexerGrammar));
    writeLexerModule(fileName, lexerGrammar.terminalNames);

    return [fileName, tablesFileName];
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

    LR1Tables tables = void;
    Nullable!LexerCandidate[] candidates = null;
    LexerRule[] rules = null;

    if (lexerGrammar.candidates.empty)
        tables = createEmptyLexerTables;
    else
    {
        auto conflictResolver = new LexerConflictResolver(lexerGrammar);
        const alternativeCount = lexerGrammar.grammar.rules.map!(rule => rule.alternatives.length).sum;

        tables = generateParser(lexerGrammar.grammar, conflictResolver).createTables;
        candidates = new Nullable!LexerCandidate[alternativeCount];
        rules = new LexerRule[alternativeCount];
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
    }
    tables.setLexerMetadata(candidates, rules, lexerGrammar.terminalNames, lexerGrammar.nonterminalNames);
    return tables;
}

private void writeLexerModule(string fileName, const string[] terminalNames)
{
    import gamma.lexgen.lalr1.TerminalRecognizerWriter : writeTerminalRecognizer;
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import std.stdio : File;

    enum fixName = "lrlexer.fix.d";
    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.writeTerminalRecognizer(terminalNames);
    includeFix(fix, output, '$', fixName);
    output.close;
}
