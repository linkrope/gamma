module $;

import S = $Lex;
import Eval = $Eval;
import gamma.runtime.SyntaxTree : SyntaxTreeNode, reset, root, positions, tree, ruleNode, setRoot;
import io : Input, Position, read;
import std.algorithm : canFind;
import log : error;

private int token;

private struct RepetitionFrame
{
    size_t alternative;
    SyntaxTreeNode[] children;
    Position position;
}

private bool repairMode;
private long errorCount;
private const(int)[][] recoveryStack;

private void advance()
{
    S.Get(token);
    repairMode = false;
}

private void recover(const int[] expected, const int[] synchronization)
{
    import log : trace;
    import std.algorithm : any, map, sort;
    import std.array : array;

    if (repairMode)
        return;
    ++errorCount;
    const items = expected.dup.sort.map!(value => S.Repr(value)).array;
    error!"syntax error, expected: %-(%s, %)\n%s"(items, S.Pos);
    while (token != 0 && !synchronization.canFind(token)
        && !recoveryStack.any!(tokens => tokens.canFind(token)))
        S.Get(token);
    trace!"restart point\n%s"(S.Pos);
    repairMode = true;
}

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

int main(string[] args)
{
    import core.stdc.stdlib : EXIT_FAILURE;
    import log : Level, levels;
    import std.getopt : getopt;
    import std.stdio : stdin;

    bool info;
    bool verbose;
    bool write;

    getopt(args, "info|i", &info, "verbose|v", &verbose, "write|w", &write);
    if (verbose)
        levels |= Level.trace;
    Input input = args.length > 1 ? read(args[1]) : read("stdin", stdin);
    reset;
    S.Init(input);
    advance;
    setRoot(parse$().address);
    while (token == 2)
        advance;
    if (token != 0)
    {
        ++errorCount;
        error!"syntax error, end expected\n%s"(S.Pos);
    }
    if (!Eval.EvalInitSucceeds())
        return EXIT_FAILURE;
    Eval.TraverseSyntaxTree(tree, positions, errorCount, root, $, info, write);
    return 0;
}

$
$
