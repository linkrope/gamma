module gamma.lexgen.CodeGenerator;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;

/**
 * Writes the traditional lexer used by Epsilon's LL parser.
 */
public string generateLexer(HyperGrammar grammar, string outputDirectory)
in (grammar.grammar.isPlain)
{
    import gamma.output.FixWriter : includeFix;
    import io : Input;
    import log : info;
    import std.algorithm : max;
    import std.exception : enforce;
    import std.format : format;
    import std.path : buildPath;
    import std.stdio : File;

    // The LL parser reserves 0, 1, and 2 for end of input, unknown token, and separator.
    enum firstUserToken = 3;
    enum predefinedTokenWidth = 8;
    enum fixName = "lexgen.fix.d";
    const compilerName = grammar.startSymbol.toString;
    const terminals = grammar.terminals;
    const moduleName = format!"%sLex"(compilerName);
    const fileName = buildPath(outputDirectory, format!"%s.d"(moduleName));
    size_t maxTokenWidth = predefinedTokenWidth;
    bool valid = true;

    info!"LexGen writing %s"(compilerName);
    foreach (terminal; terminals)
    {
        const width = terminalWidth(terminal.toString);

        valid = valid && width != 0;
        maxTokenWidth = max(maxTokenWidth, width);
    }
    enforce(valid);

    auto fix = Input(fixName, import(fixName));
    auto output = File(fileName, "w");

    includeFix(fix, output, '$', fixName);
    output.write(moduleName);
    includeFix(fix, output, '$', fixName);
    output.write(maxTokenWidth + 1);
    includeFix(fix, output, '$', fixName);
    output.write(terminals.length + firstUserToken);
    includeFix(fix, output, '$', fixName);
    foreach (terminal; terminals)
        output.writefln!"Enter(%s, %s);"(terminal.index + firstUserToken,
            terminalLiteral(terminal.toString));
    includeFix(fix, output, '$', fixName);
    output.write(moduleName);
    includeFix(fix, output, '$', fixName);
    output.close;
    return fileName;
}

private size_t terminalWidth(string spelling)
{
    import log : error;
    import std.range : front;
    import std.utf : byCodeUnit;

    if (spelling.length <= 2 || !isQuote(spelling.byCodeUnit.front)
        || spelling[1] == spelling.byCodeUnit.front || spelling[1] == '\0')
    {
        error!"token %s must be non empty string"(spelling);
        return 0;
    }

    const quote = spelling.byCodeUnit.front;
    const text = spelling[1 .. $ - 1];

    if (spelling[$ - 1] != quote || !isTraditionalToken(text, quote))
    {
        error!"token %s contains illegal char"(spelling);
        return 0;
    }
    return text.length;
}

private bool isTraditionalToken(string text, char quote)
{
    import std.algorithm : all;
    import std.ascii : isAlphaNum;
    import std.range : front;
    import std.utf : byCodeUnit;

    const first = text.byCodeUnit.front;

    if (first == '\\')
        return quote == '`' ? text.length == 1 : text.length == 2 && text[1] != '\0';
    if (first == ' ' || isQuote(first))
        return text.length == 1;
    if (isAlphaNum(first))
        return text.byCodeUnit.all!isAlphaNum;
    return text.byCodeUnit.all!(character => character > ' ' && !isAlphaNum(character)
            && !isQuote(character));
}

private bool isQuote(char character)
{
    return character == '\'' || character == '"' || character == '`';
}

private string terminalLiteral(string spelling)
{
    import std.format : format;
    import std.range : dropBackOne, dropOne, front, only;

    if (spelling.front == '\'')
        return format!"%(%s%)"(only(spelling.dropOne.dropBackOne));
    return spelling;
}
