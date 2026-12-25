module Parser;

import Lexer : Lexer;
import LRTables;
import Eval = Evaluator;
import SyntaxTreeWriter : SyntaxTreeWriter;
import gamma.runtime.lr.LR1Parser : LR1Parser;
import gamma.runtime.lr.LR1Lexer : Token;
import gamma.runtime.lr.SyntaxTreeLexer : SyntaxTreeLexer;
import gamma.runtime.SyntaxTree : SyntaxTreeNode, reset, root, positions, terminalNode, tree;
import io : Input, Position, read;

private enum int[] terminalToParserToken = $;
private enum int[] lexicalNonterminalToParserToken = $;

private class ParserLexer : SyntaxTreeLexer
{
    private int eofToken;

    private Lexer lexer;

    private Position position_;

    private SyntaxTreeNode syntaxTreeNode_;

    public this(Input input, int eofToken)
    {
        this.eofToken = eofToken;
        this.position_ = input.position;
        this.lexer = Lexer(input);
    }

    public int nextToken()
    {
        if (this.lexer.empty)
            return endOfInput;

        const token = this.lexer.front;

        this.lexer.popFront;
        this.position_ = token.position;

        final switch (token.kind)
        {
            case Token.Kind.terminal:
                this.syntaxTreeNode_ = terminalNode(this.position_);
                if (token.terminal >= terminalToParserToken.length)
                    return -1;
                return terminalToParserToken[token.terminal];
            case Token.Kind.nonterminal:
                const nonterminalIndex = token.nonterminal;

                this.syntaxTreeNode_ = SyntaxTreeNode(token.syntaxTreeAddress, this.position_);
                if (nonterminalIndex >= lexicalNonterminalToParserToken.length)
                    return -1;
                return lexicalNonterminalToParserToken[nonterminalIndex];
            case Token.Kind.end:
                return endOfInput;
            case Token.Kind.error:
                return -1;
        }
    }

    public Position position()
    {
        return this.position_;
    }

    public SyntaxTreeNode syntaxTreeNode() const
    {
        return this.syntaxTreeNode_;
    }

    private int endOfInput()
    {
        this.syntaxTreeNode_ = terminalNode(this.position_);
        return this.eofToken;
    }
}

int main(string[] args)
{
    import core.stdc.stdlib : EXIT_FAILURE;
    import log : Level, levels, trace;
    import std.getopt : getopt;
    import std.stdio : stdin, writeln;

    bool verbose;
    bool info;
    bool write;

    getopt(args,
        "info|i", &info,
        "verbose|v", &verbose,
        "write|w", &write,
    );
    if (verbose)
        levels |= Level.trace;

    Input input = args.length > 1 ? read(args[1]) : read("stdin", stdin);
    reset;

    auto lexer = new ParserLexer(input, cast(int) tables.eofTerminal);
    auto parser = new LR1Parser(tables, lexer);

    parser.parse;

    SyntaxTreeWriter writer;

    trace!"%s"(writer.write);

    if (parser.errorCount != 0)
        return EXIT_FAILURE;

    if (!Eval.EvalInitSucceeds())
        return EXIT_FAILURE;

    assert(tree.length == positions.length);

    Eval.TraverseSyntaxTree(tree, positions, 0, root, $, info, write);
    writeln("OK");


    return 0;
}
$
