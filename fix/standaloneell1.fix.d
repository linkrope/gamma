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

private noreturn fail()
{
    import core.stdc.stdlib : exit, EXIT_FAILURE;

    error!"syntax error\n%s"(S.Pos);
    exit(EXIT_FAILURE);
}

private void consume(int expected)
{
    if (token != expected)
        fail;
    S.Get(token);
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
    S.Get(token);
    setRoot(parse$().address);
    if (token != 0)
        fail;
    if (!Eval.EvalInitSucceeds())
        return EXIT_FAILURE;
    Eval.TraverseSyntaxTree(tree, positions, 0, root, $, info, write);
    return 0;
}

$
$
