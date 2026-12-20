module gamma.parsgen.ell1.LexicalAnalysis;

import gamma.grammar.Alternative : Alternative;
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

/** Classifies lexical rules and the rules that occur only at lexical tails. */
package final class LexicalAnalysis
{
    private bool valid_ = true;
    private bool[Nonterminal] lexicalNonterminals;
    private bool[Nonterminal] lexicalTailNonterminals;
    private Rule[Nonterminal] bodyByNonterminal;
    private Symbol delegate(Node) symbolOf;
    private bool delegate(Symbol) isPredicate;

    this(Grammar grammar, GrammarProperties properties, Rule[Nonterminal] bodyByNonterminal,
        Symbol delegate(Node) symbolOf, bool delegate(Symbol) isPredicate, Flag!"ignoreRegularMarks" ignoreRegularMarks)
    {
        if (ignoreRegularMarks)
            return;
        this.bodyByNonterminal = bodyByNonterminal;
        this.symbolOf = symbolOf;
        this.isPredicate = isPredicate;

        auto starred = grammar.starredNonterminals;

        foreach (nonterminal; starred.byKey)
            if (!isPredicate(nonterminal))
                collectLexical(nonterminal);
        this.lexicalTailNonterminals = this.lexicalNonterminals.dup;
        foreach (nonterminal, rule; this.bodyByNonterminal)
        {
            if (isPredicate(nonterminal))
                continue;
            if (isLexical(nonterminal))
                checkLexicalRule(grammar.startSymbol, properties, starred, nonterminal, rule);
            else
                checkSyntaxRule(starred, rule);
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

    private void checkLexicalRule(Nonterminal start, GrammarProperties properties, Set!Nonterminal starred,
        Nonterminal nonterminal, Rule rule)
    {
        if (nonterminal == start)
            lexicalError(rule.lhs.position, nonterminal in starred
                    ? "start symbol must not be a token" : "start symbol must not be a sub-token");
        if (nonterminal in starred && properties.isNullable(nonterminal))
            lexicalError(rule.lhs.position, format!"marked token %s is nullable"(nonterminal));
        foreach (alternative; rule.alternatives)
            pruneNonTailCalls(alternative);
    }

    private void pruneNonTailCalls(Alternative alternative)
    {
        bool atTail = true;

        foreach_reverse (node; alternative.rhs)
        {
            auto child = cast(Nonterminal) this.symbolOf(node);

            if (child !is null && this.isPredicate(child))
                continue;
            if (!atTail && child !is null)
                removeLexicalTail(child);
            atTail = false;
        }
    }

    private void checkSyntaxRule(Set!Nonterminal starred, Rule rule)
    {
        foreach (child, occurrence; calls(rule))
            if (isLexical(child) && !(child in starred))
                lexicalError(occurrence.position, format!"nonterminal %s calls sub-token %s"(
                        rule.lhs.nonterminal, child));
    }

    private void collectLexical(Nonterminal nonterminal)
    {
        if (isLexical(nonterminal))
            return;
        this.lexicalNonterminals[nonterminal] = true;
        if (auto rule = this.bodyByNonterminal.get(nonterminal, null))
            foreach (child, occurrence; calls(rule))
                collectLexical(child);
    }

    private void removeLexicalTail(Nonterminal nonterminal)
    {
        if (!this.lexicalTailNonterminals.remove(nonterminal))
            return;
        if (auto rule = this.bodyByNonterminal.get(nonterminal, null))
            foreach (child, occurrence; calls(rule))
                removeLexicalTail(child);
    }

    private auto calls(Rule rule)
    {
        import std.algorithm : filter, joiner, map;
        import std.typecons : tuple;

        return rule.alternatives.map!(alternative => alternative.rhs).joiner
            .map!(node => tuple(cast(Nonterminal) this.symbolOf(node), node))
            .filter!(call => call[0]!is null && !this.isPredicate(call[0]));
    }

    private void lexicalError(Position position, string message)
    {
        position.markError(message);
        this.valid_ = false;
    }
}
