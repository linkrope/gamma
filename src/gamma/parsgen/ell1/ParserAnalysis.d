module gamma.parsgen.ell1.ParserAnalysis;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Symbol : Symbol;
import gamma.parsgen.ell1.ParserModel : ParserModel;
import gamma.util.Position : markError, Position;
import set : Set;
import std.format : format;
import std.typecons : Flag, No;

/**
 * Computes the lexical classification and predictive decisions for an ELL(1) parser.
 */
package ParserAnalysis analyzeParser(Grammar grammar, Grammar plainGrammar,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals = No.parsesLexicalNonterminals)
{
    auto parserModel = new ParserModel(grammar, plainGrammar);
    auto analysis = new ParserAnalysis(parserModel, parsesLexicalNonterminals);

    parserModel.computeLookahead(analysis.lexicalValid, &analysis.crossesLexicalBoundary, &analysis.isLexicalTail);
    return analysis;
}

/**
 * Returns the analysis for an ELL(1) parser that is ready for code generation.
 */
package ParserAnalysis generateParser(Grammar grammar, Grammar plainGrammar,
    Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
{
    import std.exception : enforce;

    auto analysis = analyzeParser(grammar, plainGrammar, parsesLexicalNonterminals);

    enforce(analysis.model.valid, "invalid ELL(1) grammar");
    return analysis;
}

/**
 * Holds the ELL(1) parser model and its classification of lexical rules and tails.
 * A lexical tail is the final position in a token, including through nested calls,
 * ignoring predicates that consume no input. At a lexical tail, an option or repetition
 * can prefer to continue the token when its entry and exit lookaheads overlap.
 */
package final class ParserAnalysis
{
    private bool lexicalValid_ = true;

    private bool[Nonterminal] lexicalNonterminals = null;

    private bool[Nonterminal] lexicalTailNonterminals = null;

    private ParserModel model_;

    private this(ParserModel parserModel, Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
    {
        this.model_ = parserModel;
        if (parsesLexicalNonterminals)
            return;

        auto grammar = parserModel.sourceGrammar;
        auto starred = grammar.starredNonterminals;

        foreach (nonterminal; starred.byKey)
            if (!parserModel.isPredicate(nonterminal))
                collectLexical(nonterminal);
        this.lexicalTailNonterminals = this.lexicalNonterminals.dup;
        foreach (nonterminal; grammar.nonterminals)
        {
            if (parserModel.ruleOf(nonterminal) is null || parserModel.isPredicate(nonterminal))
                continue;
            if (isLexical(nonterminal))
                checkLexicalRule(grammar.startSymbol, starred, nonterminal);
            else
                checkSyntaxRule(starred, nonterminal);
        }
    }

    inout(ParserModel) model() inout
    {
        return this.model_;
    }

    private bool lexicalValid() const
    {
        return this.lexicalValid_;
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
        auto rule = this.model_.ruleOf(nonterminal);

        if (nonterminal == start)
            lexicalError(rule.lhs.position, nonterminal in starred
                    ? "start symbol must not be a token" : "start symbol must not be a sub-token");
        if (nonterminal in starred && this.model_.isNullable(nonterminal))
            lexicalError(rule.lhs.position, format!"marked token %s is nullable"(nonterminal));
        foreach (alternative; rule.alternatives)
            pruneNonTailCalls(alternative.rhs);
    }

    private void pruneNonTailCalls(Node[] nodes)
    {
        bool atTail = true;

        foreach_reverse (node; nodes)
        {
            auto child = cast(Nonterminal) this.model_.symbolOf(node);

            if (child !is null && this.model_.isPredicate(child))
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
        if (this.model_.ruleOf(nonterminal) !is null)
            foreach (child, occurrence; calls(nonterminal))
                collectLexical(child);
    }

    private void removeLexicalTail(Nonterminal nonterminal)
    {
        if (!this.lexicalTailNonterminals.remove(nonterminal))
            return;
        if (this.model_.ruleOf(nonterminal) !is null)
            foreach (child, occurrence; calls(nonterminal))
                removeLexicalTail(child);
    }

    private auto calls(Nonterminal nonterminal)
    {
        import std.algorithm : filter, joiner, map;
        import std.typecons : tuple;

        return this.model_.ruleOf(nonterminal).alternatives.map!(alternative => alternative.rhs).joiner
            .map!(node => tuple(cast(Nonterminal) this.model_.symbolOf(node), node))
            .filter!(call => call[0]!is null && !this.model_.isPredicate(call[0]));
    }

    private void lexicalError(Position position, string message)
    {
        position.markError(message);
        this.lexicalValid_ = false;
    }
}
