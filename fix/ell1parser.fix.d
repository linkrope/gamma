module Parser;

import S = Lexer;
import Eval = Evaluator;
import gamma.runtime.SyntaxTree : SyntaxTreeNode, reset, root, positions, tree, ruleNode, setRoot;
import io : Input, Position, read;
import std.algorithm : canFind;
import log : error;

private int token;

private bool repairMode;
private long errorCount;
private const(int)[][] recoveryStack;

int main(string[] args)
{
    import core.stdc.stdlib : EXIT_FAILURE;
    import log : Level, levels;
    import std.exception : ErrnoException;
    import std.getopt : defaultGetoptPrinter, getopt, GetoptResult;
    import std.range : dropOne, empty, front;
    import std.stdio : stdin, writefln, writeln;

    bool info = false;
    bool verbose = false;
    bool write = false;
    GetoptResult result;

    try
    {
        result = getopt(args,
            "info|i", "Show heap usage information.", &info,
            "verbose|v", "Print verbose parser error messages.", &verbose,
            "write|w", "Toggle default for writing output.", &write);
    }
    catch (Exception exception)
    {
        error!"%s"(exception.msg);
        return EXIT_FAILURE;
    }
    if (result.helpWanted)
    {
        import std.path : baseName;

        writefln!"Usage: %s [options] <file>..."(args.front.baseName);
        writeln("Compile each file.");
        defaultGetoptPrinter("Options:", result.options);
        return 0;
    }
    if (verbose)
        levels |= Level.trace;
    try
    {
        if (args.dropOne.empty)
            return compile(read("stdin", stdin), info, write);
        foreach (arg; args.dropOne)
        {
            const status = compile(read(arg), info, write);

            if (status != 0)
                return status;
        }
    }
    catch (ErrnoException exception)
    {
        error!"%s"(exception.msg);
        return EXIT_FAILURE;
    }
    return 0;
}

private int compile(Input input, bool info, bool write)
{
    import core.stdc.stdlib : EXIT_FAILURE;

    reset;
    errorCount = 0;
    recoveryStack = null;
    S.Init(input);
    advance;
    setRoot(parse$.address);
    while (token == S.whitespace)
        advance;
    if (token != S.eot)
    {
        ++errorCount;
        error!"syntax error, end expected\n%s"(S.Pos);
    }
    if (!Eval.EvalInitSucceeds)
        return EXIT_FAILURE;
    Eval.TraverseSyntaxTree(tree, positions, errorCount, root, $, info, write);
    return 0;
}

$
private void consume(int expected, const int[] synchronization)
{
    import log : trace;

    if (token != expected)
        recover([expected], synchronization);
    if (token == expected)
        advance;
    else
        trace!"symbol inserted: %s\n%s"(S.Repr(expected), S.Pos);
}

private void recover(const int[] expected, const int[] synchronization)
{
    import log : trace;
    import std.algorithm : any, map;
    import std.array : array;

    if (repairMode)
        return;
    ++errorCount;
    const items = expected.map!(value => S.Repr(value)).array;
    error!"syntax error, expected: %-(%s, %)\n%s"(items, S.Pos);
    while (token != S.eot && !synchronization.canFind(token)
        && !recoveryStack.any!(tokens => tokens.canFind(token)))
        S.Get(token);
    trace!"restart point\n%s"(S.Pos);
    repairMode = true;
}

private void advance()
{
    S.Get(token);
    repairMode = false;
}

/**
 * Stores the selected alternative, child nodes, and starting position of one repetition iteration.
 * When the loop exits, the parser builds the empty alternative, then walks the frames in reverse.
 * It appends the tree built so far as the last child of each frame's rule node, forming the
 * right-recursive tree expected by the evaluator.
 */
private struct RepetitionFrame
{
    size_t alternative;

    SyntaxTreeNode[] children;

    Position position;
}
$
