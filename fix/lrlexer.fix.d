module Lexer;

import LexerTables : lexerTables = tables, lexerCandidates, lexerRules, terminalNames, nonterminalNames;
import gamma.runtime.lr.LR1Lexer : LR1Lexer, TerminalCandidate, Token;
import io : Input;
import log : error, trace;
import std.range : empty;
import std.typecons : Nullable, nullable;

$

public struct Lexer
{
    private LR1Lexer lexer;

    public this(Input input)
    {
        if (!lexerCandidates.empty)
            this.lexer = LR1Lexer(input, lexerTables, lexerCandidates, lexerRules, input => terminalCandidate(input));
    }

    public bool empty() const
    {
        return lexerCandidates.empty || this.lexer.empty;
    }

    public Token front() const
    in (!empty)
    {
        return this.lexer.front;
    }

    public void popFront()
    in (!empty)
    {
        traceToken(this.lexer.front);
        this.lexer.popFront;
    }
}

private void traceToken(Token token)
{
    final switch (token.kind)
    {
        case Token.Kind.terminal:
            trace!"lexer terminal %s\n%s"(terminalNames[token.terminal], token.position);
            return;
        case Token.Kind.nonterminal:
            const nonterminalIndex = token.nonterminal;

            trace!"lexer nonterminal %s\n%s"(nonterminalNames[nonterminalIndex], token.position);
            return;
        case Token.Kind.end:
            trace!"lexer end";
            return;
        case Token.Kind.error:
            error!"%s\n%s"(token.errorMessage.get("unknown token"), token.position);
            return;
    }
}
$
