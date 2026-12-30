module gamma.parsgen.ell1.LexicalProperties;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.grammar.Symbol : Symbol;
import gamma.util.Position : markError, Position;
import set : Set;
import std.format : format;
import std.typecons : Flag;

/**
 * Classifies lexical rules and tails in the ELL(1) parser.
 * A lexical tail is the final position in a token, including through nested calls,
 * ignoring predicates that consume no input. At a lexical tail, an option or repetition
 * can prefer to continue the token when its entry and exit lookaheads overlap.
 */
package final class LexicalProperties
{
    private bool valid_ = true;

    private bool[Nonterminal] lexicalNonterminals = null;

    private bool[Nonterminal] lexicalTailNonterminals = null;

    private GrammarProperties properties;

    private Nonterminal startSymbol;

    this(Grammar grammar, GrammarProperties properties, Rule[] rulesByNonterminal,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
    in (rulesByNonterminal.length == grammar.nonterminals.length)
    {
        this.properties = properties;
        this.startSymbol = grammar.startSymbol;
        if (parsesLexicalNonterminals)
            return;

        auto starred = grammar.starredNonterminals;

        foreach (nonterminal; starred.byKey)
            if (!isPredicate(nonterminal))
                collectLexical(nonterminal, rulesByNonterminal);
        this.lexicalTailNonterminals = this.lexicalNonterminals.dup;
        foreach (nonterminal; grammar.nonterminals)
        {
            auto rule = rulesByNonterminal[nonterminal.index];

            if (rule is null || isPredicate(nonterminal))
                continue;
            if (isLexical(nonterminal))
                checkLexicalRule(starred, nonterminal, rule, rulesByNonterminal);
            else
                checkSyntaxRule(starred, nonterminal, rule);
        }
    }

    bool valid() const
    {
        return this.valid_;
    }

    bool isLexical(Nonterminal nonterminal) const
    {
        return (nonterminal in this.lexicalNonterminals) !is null;
    }

    bool isLexicalTail(Nonterminal nonterminal) const
    {
        return (nonterminal in this.lexicalTailNonterminals) !is null;
    }

    bool crossesLexicalBoundary(Nonterminal lhs, Symbol rhs) const
    {
        return !isLexical(lhs) && isLexical(cast(Nonterminal) rhs);
    }

    private void checkLexicalRule(Set!Nonterminal starred, Nonterminal nonterminal, Rule rule,
        Rule[] rulesByNonterminal)
    {
        if (nonterminal == this.startSymbol)
            lexicalError(rule.lhs.position, nonterminal in starred
                    ? "start symbol must not be a token" : "start symbol must not be a sub-token");
        if (nonterminal in starred && this.properties.isNullable(nonterminal))
            lexicalError(rule.lhs.position, format!"marked token %s is nullable"(nonterminal));
        foreach (alternative; rule.alternatives)
            pruneNonTailCalls(alternative.rhs, rulesByNonterminal);
    }

    private void pruneNonTailCalls(Node[] nodes, Rule[] rulesByNonterminal)
    {
        bool atTail = true;

        foreach_reverse (node; nodes)
        {
            auto child = cast(Nonterminal) parserSymbolOf(node);

            if (child !is null && isPredicate(child))
                continue;
            if (!atTail && child !is null)
                removeLexicalTail(child, rulesByNonterminal);
            atTail = false;
        }
    }

    private void checkSyntaxRule(Set!Nonterminal starred, Nonterminal nonterminal, Rule rule)
    {
        foreach (child, occurrence; calls(rule))
            if (isLexical(child) && !(child in starred))
                lexicalError(occurrence.position, format!"nonterminal %s calls sub-token %s"(
                        nonterminal, child));
    }

    private void collectLexical(Nonterminal nonterminal, Rule[] rulesByNonterminal)
    {
        if (isLexical(nonterminal))
            return;
        this.lexicalNonterminals[nonterminal] = true;
        if (auto rule = rulesByNonterminal[nonterminal.index])
            foreach (child, occurrence; calls(rule))
                collectLexical(child, rulesByNonterminal);
    }

    private void removeLexicalTail(Nonterminal nonterminal, Rule[] rulesByNonterminal)
    {
        if (!this.lexicalTailNonterminals.remove(nonterminal))
            return;
        if (auto rule = rulesByNonterminal[nonterminal.index])
            foreach (child, occurrence; calls(rule))
                removeLexicalTail(child, rulesByNonterminal);
    }

    private auto calls(Rule rule)
    {
        import std.algorithm : filter, joiner, map;
        import std.typecons : tuple;

        return rule.alternatives.map!(alternative => alternative.rhs).joiner
            .map!(node => tuple(cast(Nonterminal) parserSymbolOf(node), node))
            .filter!(call => call[0]!is null && !isPredicate(call[0]));
    }

    private bool isPredicate(Symbol symbol)
    {
        return isParserPredicate(symbol, this.startSymbol, this.properties);
    }

    private void lexicalError(Position position, string message)
    {
        position.markError(message);
        this.valid_ = false;
    }
}

package Symbol parserSymbolOf(Node node)
{
    import gamma.grammar.hyper.Operator : Operator;
    import gamma.grammar.SymbolNode : SymbolNode;

    if (auto operator = cast(Operator) node)
        return operator.rule.lhs.nonterminal;

    auto occurrence = cast(SymbolNode) node;

    assert(occurrence !is null);
    return occurrence.symbol;
}

package bool isParserPredicate(Symbol symbol, Nonterminal startSymbol, GrammarProperties properties)
{
    return symbol != startSymbol && properties.isStrongNullable(symbol);
}
