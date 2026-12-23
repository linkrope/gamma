module gamma.parsgen.ell1.LexicalAnalysis;

import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar;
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
    private LoweredGrammar grammar;
    private Symbol delegate(Node) symbolOf;
    private bool delegate(Symbol) isPredicate;

    this(LoweredGrammar grammar, GrammarProperties properties,
        Symbol delegate(Node) symbolOf, bool delegate(Symbol) isPredicate,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
    {
        if (parsesLexicalNonterminals)
            return;
        this.grammar = grammar;
        this.symbolOf = symbolOf;
        this.isPredicate = isPredicate;

        auto starred = grammar.starredNonterminals;

        foreach (nonterminal; starred.byKey)
            if (!isPredicate(nonterminal))
                collectLexical(nonterminal);
        this.lexicalTailNonterminals = this.lexicalNonterminals.dup;
        foreach (rule; grammar.rules)
        {
            auto nonterminal = rule.lhs.nonterminal;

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
        auto restoredRule = this.grammar.restoredRule(rule);

        foreach (alternative; restoredRule.entryAlternatives)
            pruneNonTailCalls(restoredRule.bodyNodes(alternative));
    }

    private void pruneNonTailCalls(Node[] nodes)
    {
        bool atTail = true;

        foreach_reverse (node; nodes)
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
        if (auto rule = this.grammar.ruleOf(nonterminal))
            foreach (child, occurrence; calls(rule))
                collectLexical(child);
    }

    private void removeLexicalTail(Nonterminal nonterminal)
    {
        if (!this.lexicalTailNonterminals.remove(nonterminal))
            return;
        if (auto rule = this.grammar.ruleOf(nonterminal))
            foreach (child, occurrence; calls(rule))
                removeLexicalTail(child);
    }

    private auto calls(Rule rule)
    {
        import std.algorithm : filter, joiner, map;
        import std.typecons : tuple;

        auto restoredRule = this.grammar.restoredRule(rule);

        return restoredRule.entryAlternatives.map!(alternative => restoredRule.bodyNodes(alternative)).joiner
            .map!(node => tuple(cast(Nonterminal) this.symbolOf(node), node))
            .filter!(call => call[0]!is null && !this.isPredicate(call[0]));
    }

    private void lexicalError(Position position, string message)
    {
        position.markError(message);
        this.valid_ = false;
    }
}
