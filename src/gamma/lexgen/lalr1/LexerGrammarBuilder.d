module gamma.lexgen.lalr1.LexerGrammarBuilder;

import gamma.grammar.Alternative;
import gamma.grammar.Grammar;
import gamma.grammar.GrammarBuilder;
import gamma.grammar.GrammarProperties;
import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.grammar.LhsNode;
import gamma.grammar.Node;
import gamma.grammar.Nonterminal;
import gamma.grammar.SymbolNode;
import gamma.grammar.Terminal;
import gamma.runtime.lr.LR1ParserTables : LexerCandidate, LexerRule;
import gamma.util.Position;
import io : UndefPos;
import std.range : empty;
import std.typecons : Flag, No;

/**
 * The character grammar used by the EAG lexer.
 * Its metadata maps reductions back to source terminals and hyper rules,
 * deliberately avoiding compact parser-table IDs.
 */
public struct LexerGrammar
{
    Grammar grammar;

    Terminal tokenEnd;

    Nonterminal[Terminal] nonterminalByTerminal;

    LexerCandidate[Alternative] candidates;

    LexerRule[Alternative] rules;

    size_t[][Nonterminal] lexicalNonterminalOwners;

    string[] terminalNames;

    string[] nonterminalNames;
}

public LexerGrammar toLexerGrammar(HyperGrammar hyperGrammar,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals)
in (hyperGrammar.grammar.isPlain)
{
    import set : Set;
    import std.conv : to;
    import std.utf : byDchar;

    GrammarBuilder builder;
    auto positions = hyperGrammar.terminalPositions;
    auto root = builder.buildNonterminal("(LexStart)");
    auto candidate = builder.buildNonterminal("(Token)");
    auto tokenEnd = builder.buildTerminal("(token-end)");

    builder.add(new Alternative(new LhsNode(root, UndefPos),
            [new SymbolNode(candidate, UndefPos), new SymbolNode(tokenEnd, UndefPos)],
            UndefPos));

    string[] terminalNames = new string[hyperGrammar.terminals.length];
    string[] nonterminalNames = new string[hyperGrammar.nonterminals.length];
    LexerCandidate[Alternative] candidates = null;
    LexerRule[Alternative] rules = null;
    size_t[][Nonterminal] lexicalNonterminalOwners = null;
    Nonterminal[Terminal] nonterminalByTerminal = null;
    Nonterminal[Nonterminal] lexicalNonterminals = null;
    auto starredNonterminals = parsesLexicalNonterminals
        ? Set!Nonterminal() : hyperGrammar.starredNonterminals;
    auto properties = new GrammarProperties(hyperGrammar, starredNonterminals);

    foreach (nonterminal; starredNonterminals.byKey)
    {
        if (properties.isNullable(nonterminal))
        {
            hyperGrammar.ruleOf(nonterminal)
                .lhs.position
                .markError("nullable lexical nonterminal " ~ nonterminal.toString);
            throw new Exception("nullable lexical nonterminal");
        }
    }

    foreach (nonterminal; hyperGrammar.nonterminals)
    {
        nonterminalNames[nonterminal.index] = nonterminal.toString;
        if (properties.isLexicalNonterminal(nonterminal))
            lexicalNonterminals[nonterminal] = builder.buildNonterminal(nonterminal.toString);
    }

    void collectLexicalNonterminalOwners(Nonterminal source, size_t owner,
        Set!Nonterminal visited = Set!Nonterminal())
    {
        if (source in visited)
            return;

        visited.add(source);
        lexicalNonterminalOwners[lexicalNonterminals[source]] ~= owner;
        foreach (alternative; hyperGrammar.ruleOf(source).alternatives)
            foreach (node; alternative.rhs)
            {
                auto symbolNode = cast(SymbolNode) node;

                assert(symbolNode !is null);

                if (auto nonterminal = cast(Nonterminal) symbolNode.symbol)
                    collectLexicalNonterminalOwners(nonterminal, owner, visited);
            }
    }

    foreach (nonterminal; starredNonterminals.byKey)
        collectLexicalNonterminalOwners(nonterminal, nonterminal.index);

    /**
     * Looks up or creates a synthetic nonterminal in the character grammar
     * that recognizes the spelling of an original grammar terminal.
     */
    Nonterminal terminalNonterminal(Terminal terminal)
    {
        if (auto nonterminal = terminal in nonterminalByTerminal)
            return *nonterminal;

        const quotedRepresentation = terminal.toString;
        const representation = quotedRepresentation[1 .. $ - 1];

        assert(!representation.empty, "an empty quoted terminal cannot be a lexer token");

        const Position position = positions.get(terminal, UndefPos);
        auto nonterminal = builder.buildNonterminal("(Lex " ~ terminal.index.to!string ~ ")");
        Node[] rhs = null;

        foreach (character; representation.byDchar)
        {
            auto characterTerminal = builder.buildTerminal(character.to!string);

            rhs ~= new SymbolNode(characterTerminal, position);
        }

        auto alternative = new Alternative(new LhsNode(nonterminal, position), rhs, position);

        builder.add(alternative);
        nonterminalByTerminal[terminal] = nonterminal;
        rules[alternative] = LexerRule(size_t.max, size_t.max, terminal.index);
        return nonterminal;
    }

    Set!Terminal parserTerminals;

    foreach (rule; hyperGrammar.rules)
    {
        if (properties.isLexicalNonterminal(rule.lhs.nonterminal)
            || properties.isStrongNullable(rule.lhs.nonterminal))
            continue;
        foreach (alternative; rule.alternatives)
            foreach (node; alternative.rhs)
                if (auto terminal = cast(Terminal)(cast(SymbolNode) node).symbol)
                    parserTerminals.add(terminal);
    }

    foreach (terminal; hyperGrammar.terminals)
    {
        if (terminal !in parserTerminals)
            continue;

        terminalNames[terminal.index] = terminal.toString;
    }

    if (starredNonterminals.empty)
    {
        foreach (terminal; hyperGrammar.terminals)
        {
            if (terminal !in parserTerminals)
                continue;

            const Position position = positions.get(terminal, UndefPos);
            auto alternative = new Alternative(new LhsNode(candidate, position),
                [new SymbolNode(terminalNonterminal(terminal), position)], position);

            builder.add(alternative);
            candidates[alternative] = LexerCandidate(LexerCandidate.Kind.terminal,
                terminal.index);
        }
    }

    foreach (rule; hyperGrammar.rules)
    {
        Nonterminal sourceNonterminal = rule.lhs.nonterminal;

        if (!properties.isLexicalNonterminal(sourceNonterminal))
            continue;

        foreach (alternativeIndex, alternative; rule.alternatives)
        {
            Node[] rhs = null;
            foreach (node; alternative.rhs)
            {
                auto symbolNode = cast(SymbolNode) node;

                assert(symbolNode !is null);

                if (auto terminal = cast(Terminal) symbolNode.symbol)
                    rhs ~= new SymbolNode(terminalNonterminal(terminal), symbolNode.position);
                else
                {
                    auto nonterminal = cast(Nonterminal) symbolNode.symbol;

                    assert(nonterminal in lexicalNonterminals);
                    rhs ~= new SymbolNode(lexicalNonterminals[nonterminal], symbolNode.position);
                }
            }

            auto copiedAlternative = new Alternative(
                new LhsNode(lexicalNonterminals[sourceNonterminal], alternative.lhs.position),
                rhs, alternative.position);

            builder.add(copiedAlternative);
            rules[copiedAlternative] = LexerRule(sourceNonterminal.index, alternativeIndex + 1, size_t.max);
        }
    }

    foreach (nonterminal; starredNonterminals.byKey)
    {
        const Position position = hyperGrammar.ruleOf(nonterminal).lhs.position;
        auto alternative = new Alternative(new LhsNode(candidate, position),
            [new SymbolNode(lexicalNonterminals[nonterminal], position)], position);

        builder.add(alternative);
        candidates[alternative] = LexerCandidate(LexerCandidate.Kind.nonterminal, nonterminal.index);
    }

    return LexerGrammar(builder.getGrammar(root), tokenEnd, nonterminalByTerminal, candidates, rules,
        lexicalNonterminalOwners, terminalNames, nonterminalNames);
}

private Position[Terminal] terminalPositions(HyperGrammar hyperGrammar)
{
    Position[Terminal] result = null;

    foreach (rule; hyperGrammar.rules)
    {
        foreach (alternative; rule.alternatives)
        {
            foreach (node; alternative.rhs)
            {
                auto symbolNode = cast(SymbolNode) node;

                if (symbolNode is null)
                    continue;

                if (auto terminal = cast(Terminal) symbolNode.symbol)
                    if (terminal !in result)
                        result[terminal] = symbolNode.position;
            }
        }
    }
    return result;
}
