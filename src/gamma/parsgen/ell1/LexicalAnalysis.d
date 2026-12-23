module gamma.parsgen.ell1.LexicalAnalysis;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Symbol : Symbol;
import gamma.parsgen.ell1.Analysis : Analysis;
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
    private Analysis analysis;

    this(Grammar grammar, Analysis analysis,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
    {
        if (parsesLexicalNonterminals)
            return;
        this.analysis = analysis;

        auto starred = grammar.starredNonterminals;

        foreach (nonterminal; starred.byKey)
            if (!analysis.isPredicate(nonterminal))
                collectLexical(nonterminal);
        this.lexicalTailNonterminals = this.lexicalNonterminals.dup;
        foreach (nonterminal; grammar.nonterminals)
        {
            if (analysis.ruleOf(nonterminal) is null || analysis.isPredicate(nonterminal))
                continue;
            if (isLexical(nonterminal))
                checkLexicalRule(grammar.startSymbol, starred, nonterminal);
            else
                checkSyntaxRule(starred, nonterminal);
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

    private void checkLexicalRule(Nonterminal start, Set!Nonterminal starred, Nonterminal nonterminal)
    {
        auto rule = this.analysis.ruleOf(nonterminal);

        if (nonterminal == start)
            lexicalError(rule.lhs.position, nonterminal in starred
                    ? "start symbol must not be a token" : "start symbol must not be a sub-token");
        if (nonterminal in starred && this.analysis.isNullable(nonterminal))
            lexicalError(rule.lhs.position, format!"marked token %s is nullable"(nonterminal));
        foreach (alternative; rule.alternatives)
            pruneNonTailCalls(alternative.rhs);
    }

    private void pruneNonTailCalls(Node[] nodes)
    {
        bool atTail = true;

        foreach_reverse (node; nodes)
        {
            auto child = cast(Nonterminal) this.analysis.symbolOf(node);

            if (child !is null && this.analysis.isPredicate(child))
                continue;
            if (!atTail && child !is null)
                removeLexicalTail(child);
            atTail = false;
        }
    }

    private void checkSyntaxRule(Set!Nonterminal starred, Nonterminal nonterminal)
    {
        foreach (child, occurrence; calls(nonterminal))
            if (isLexical(child) && !(child in starred))
                lexicalError(occurrence.position, format!"nonterminal %s calls sub-token %s"(
                        nonterminal, child));
    }

    private void collectLexical(Nonterminal nonterminal)
    {
        if (isLexical(nonterminal))
            return;
        this.lexicalNonterminals[nonterminal] = true;
        if (this.analysis.ruleOf(nonterminal) !is null)
            foreach (child, occurrence; calls(nonterminal))
                collectLexical(child);
    }

    private void removeLexicalTail(Nonterminal nonterminal)
    {
        if (!this.lexicalTailNonterminals.remove(nonterminal))
            return;
        if (this.analysis.ruleOf(nonterminal) !is null)
            foreach (child, occurrence; calls(nonterminal))
                removeLexicalTail(child);
    }

    private auto calls(Nonterminal nonterminal)
    {
        import std.algorithm : filter, joiner, map;
        import std.typecons : tuple;

        return this.analysis.ruleOf(nonterminal).alternatives.map!(alternative => alternative.rhs).joiner
            .map!(node => tuple(cast(Nonterminal) this.analysis.symbolOf(node), node))
            .filter!(call => call[0]!is null && !this.analysis.isPredicate(call[0]));
    }

    private void lexicalError(Position position, string message)
    {
        position.markError(message);
        this.valid_ = false;
    }
}
