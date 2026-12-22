//          Copyright Mario Kröplin 2025.
// Distributed under the Boost Software License, Version 1.0.
//    (See accompanying file LICENSE_1_0.txt or copy at
//          https://www.boost.org/LICENSE_1_0.txt)

module gamma.main;

import argparse;
import epsilon.eag : epsilonEAG = eag;
import epsilon.settings;
import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.input.epsilang.analyzer : Analyzer;
import gamma.lexgen.CodeGenerator : generateLexer;
import gamma.output.ParserOutputOptions : ParserOutputOptions;
import io : Input, read;
import log;
import runtime;
import std.format : format;
import std.range;
import std.typecons : No, Yes;

mixin CLI!(config, Arguments).main!command;

Config config()
{
    Config config;

    config.bundling = true;
    return config;
}

@(Command(null).Description("Compile each Extended Affix Grammar FILE into a compiler"))
struct Arguments
{
    @(PositionalArgument(0).Optional().Placeholder("FILE").Description("Extended-Affix Grammar FILE"))
    string[] files;

    @(NamedArgument.Description("Disable collapsing constant trees"))
    bool c;

    @(NamedArgument("g", "generate").Description("Generate only, do not compile"))
    bool generate;

    @(NamedArgument.Description("Disable optimizing of variable storage in compiled compiler"))
    bool o;

    @(NamedArgument.Description("Parser ignores regular token marks at hyper-nonterminals"))
    bool p;

    @(NamedArgument.Description("Disable reference counting in compiled compiler"))
    bool r;

    @(NamedArgument("s", "space").Description("Compiled compiler uses space instead of newline as separator"))
    bool space;

    @(NamedArgument("v", "verbose").Description("Print debug output"))
    bool verbose;

    @(NamedArgument("w", "write").Description("Write compilation output as default"))
    bool write;

    @(NamedArgument.Description("Generate LR(1) parser using LALR tables"))
    bool lalr;

    @(NamedArgument.Description("Generate SLAG evaluator"))
    bool slag;

    @(NamedArgument.Description("Generate single-sweep evaluator"))
    bool sweep;

    @(NamedArgument.Description("Generate SOAG evaluator"))
    bool soag;

    @(NamedArgument("output-directory").Placeholder("DIRECTORY").Description("Write compiled compiler to DIRECTORY"))
    string outputDirectory;

    @(NamedArgument("runtime").Placeholder("DIRECTORY").Description("Use the gamma runtime package in DIRECTORY"))
    string runtime;

    @(NamedArgument.Description("Show error positions language-server friendly as offsets"))
    bool offset;

    @(NamedArgument("version").Description("Show version and exit"))
    bool showVersion;

    void validateOptions() const
    {
        import core.stdc.stdlib : exit, EXIT_FAILURE;
        import std.typecons : tuple;

        alias Conflict = tuple!("option1", "option2");

        static foreach (conflict; [
            Conflict("lalr", "slag"),
            Conflict("slag", "sweep"),
            Conflict("slag", "soag"),
            Conflict("sweep", "soag"),
        ])
        {
            if (__traits(getMember, this, conflict.option1)
                && __traits(getMember, this, conflict.option2))
            {
                error!"--%s cannot be combined with --%s"(conflict.option1, conflict.option2);
                exit(EXIT_FAILURE);
            }
        }
    }
}

void command(Arguments arguments)
{
    import core.stdc.stdlib : exit, EXIT_FAILURE;
    import std.exception : ErrnoException;

    if (arguments.showVersion)
    {
        import std.stdio : writeln;
        import std.string : strip;

        writeln("gamma " ~ import("dubhash.txt").strip);
        return;
    }

    arguments.validateOptions;
    with (arguments)
    {
        if (verbose)
            levels |= Level.trace;

        if (!slag && !sweep && !soag)
        {
            // try all evaluators until one fits
            slag = !lalr;
            sweep = true;
            soag = true;
        }
    }
    try
    {
        import std.stdio : stdin;

        const offset = arguments.offset ? Yes.offset : No.offset;

        if (arguments.files.empty)
            compile(read("stdin", stdin, offset), arguments);

        foreach (file; arguments.files)
            compile(read(file, offset), arguments);
    }
    catch (ErrnoException exception)
    {
        error!"%s"(exception.msg);
        exit(EXIT_FAILURE);
    }
    catch (Exception exception)
    {
        exit(EXIT_FAILURE);
    }
}

void compile(Input input, const Arguments arguments)
{
    import ELL1Gen = epsilon.ell1gen;
    import Predicates = epsilon.predicates;
    import SLAGGen = epsilon.slaggen;
    import SOAGGen = epsilon.soag.soaggen;
    import Sweep = epsilon.sweep;
    import gamma.input.EAGBuilder : toEAG;
    import std.exception : enforce;

    const settings = createSettings(arguments);
    auto eag = (new Analyzer).analyze(input);

    epsilonEAG = eag.toEAG;

    Predicates.Check;

    string[] fileNames = null;
    bool needsTree = false;
    bool success = false;

    if (arguments.slag)
    {
        const isSLAG = SLAGGen.Test;

        if (isSLAG)
        {
            auto hyperGrammar = eag.plainHyperGrammar;
            const lexer = generateLexer(hyperGrammar, hyperGrammar.startSymbol.toString, settings.outputDirectory);

            fileNames = [ELL1Gen.Generate(settings)] ~ lexer.fileNames;
            success = true;
        }
    }
    if (!success && arguments.sweep)
    {
        const isSweep = Sweep.Test(settings);

        if (isSweep)
        {
            fileNames = Sweep.Generate(settings) ~ fileNames;
            needsTree = true;
            success = true;
        }
    }
    if (!success && arguments.soag)
    {
        fileNames = SOAGGen.Generate(settings) ~ fileNames;
        needsTree = true;
        if (arguments.verbose)
        {
            import protocol = epsilon.soag.protocol;

            protocol.WriteRulesL4;
            protocol.WriteSyms;
        }
        success = true;
    }

    enforce(success);

    if (arguments.lalr)
    {
        fileNames = generateLALRModules(eag.plainHyperGrammar, epsilonEAG.hyperArityMask, settings)
            ~ fileNames;
    }
    else if (needsTree)
    {
        fileNames = generateELL1Modules(eag.plainHyperGrammar, epsilonEAG.hyperArityMask, settings)
            ~ fileNames;
    }

    settings.outputDirectory.generateRecipe(fileNames, arguments);

    if (!arguments.generate)
        settings.outputDirectory.build;
}

private string[] generateELL1Modules(HyperGrammar hyperGrammar, int hyperArityMask,
    const Settings settings)
{
    import gamma.parsgen.ell1.Analysis : generateParser;
    import gamma.parsgen.ell1.CodeGenerator : generateCode;

    const parsesLexicalNonterminals = settings.p
        ? Yes.parsesLexicalNonterminals : No.parsesLexicalNonterminals;
    const compilerName = hyperGrammar.startSymbol.toString;
    const lexer = generateLexer(hyperGrammar, compilerName, settings.outputDirectory);
    const options = ParserOutputOptions(settings.outputDirectory, compilerName, format!"%sEval"(compilerName),
        lexer.moduleName, hyperArityMask);
    auto parser = generateParser(hyperGrammar.loweredGrammar, parsesLexicalNonterminals);

    return generateCode(hyperGrammar.loweredGrammar, parser, options) ~ lexer.fileNames;
}

private string[] generateLALRModules(HyperGrammar hyperGrammar, int hyperArityMask,
    const Settings settings)
{
    import gamma.lexgen.lalr1.CodeGenerator : generateLexer;
    import gamma.parsgen.lalr1.CodeGenerator : generateCode;
    import gamma.parsgen.lalr1.ParserGrammarBuilder : toParserGrammar;
    import gamma.parsgen.lalr1.PennelloDeRemer : generateParser;

    const parsesLexicalNonterminals = settings.p
        ? Yes.parsesLexicalNonterminals : No.parsesLexicalNonterminals;
    const compilerName = hyperGrammar.startSymbol.toString;
    const lexer = generateLexer(hyperGrammar, compilerName, settings.outputDirectory, parsesLexicalNonterminals);
    const options = ParserOutputOptions(settings.outputDirectory, compilerName, format!"%sEval"(compilerName),
        lexer.moduleName, hyperArityMask);
    auto parserGrammar = hyperGrammar.toParserGrammar(parsesLexicalNonterminals);
    auto parserTables = generateParser(parserGrammar.grammar);

    return generateCode(hyperGrammar, parserTables, parserGrammar, options) ~ lexer.fileNames;
}

Settings createSettings(const Arguments arguments)
{
    with (arguments)
    {
        Settings settings;

        settings.c = c;
        settings.o = o;
        settings.p = p;
        settings.r = r;
        settings.space = space;
        settings.write = write;
        settings.outputDirectory = outputDirectory.empty ? createTempDirectory : outputDirectory;
        return settings;
    }
}

string createTempDirectory()
{
    import std.file : mkdirRecurse, tempDir;
    import std.path : buildPath;
    import std.process : thisProcessID;

    import std.stdio : writeln;

    const tempDirectory = buildPath(tempDir, format!"gamma-%s"(thisProcessID));

    trace!"using temp directory: %s"(tempDirectory);
    mkdirRecurse(tempDirectory);
    return tempDirectory;
}

void generateRecipe(const string outputDirectory, const string[] fileNames, const Arguments arguments)
{
    import std.algorithm : map;
    import std.file : write;
    import std.path : baseName, buildPath;
    import std.string : outdent, stripLeft;

    enum content = `
        {
            "name": "compiler",
            "targetName": "%s",
            "targetPath": %s,
            "targetType": "executable",
            "sourceFiles": [%(%s, %)],
            "stringImportPaths": ["."],
            "dependencies": {
                "gamma:runtime": %s
            }
        }
        `.outdent.stripLeft;
    const name = fileNames.front.baseName(".d");
    const outputPath = arguments.outputDirectory.empty ? "." : arguments.outputDirectory;
    buildPath(outputDirectory, "dub.json")
        .write(format!content(name, outputPath.jsonPathLiteral, fileNames.map!baseName,
                arguments.runtimeDependency));
}

string runtimeDependency(const Arguments arguments)
{

    if (arguments.runtime.empty)
        return `"*"`;

    return format!`{"path": %s}`(arguments.runtime.jsonPathLiteral);
}

void build(const string outputDirectory)
{
    import core.stdc.stdlib : exit;
    import std.process : spawnProcess, wait;

    const args = ["dub", "build"];

    trace!"%-(%s %)"(args);

    const status = wait(spawnProcess(args, workDir: outputDirectory));

    if (status)
        exit(status);
}

string jsonPathLiteral(const string path)
{
    import std.json : JSONValue;
    import std.path : absolutePath, buildNormalizedPath;
    import std.string : tr;

    // use forward slashes so DUB can read Windows paths from JSON
    return JSONValue(path.absolutePath.buildNormalizedPath.tr(`\`, "/")).toString;
}
