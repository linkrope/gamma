module gamma.parsgen.ell1.LexicalProperties;

import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarProperties : GrammarProperties;
import gamma.grammar.hyper.Operator : Operator;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.grammar.Symbol : Symbol;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.util.Position : markError, Position;
import set : Set;
import std.algorithm : filter, map;
import std.array : array;
import std.format : format;
import std.typecons : Flag, Tuple;

private alias NonterminalOccurrence = Tuple!(Nonterminal, "nonterminal", Node, "node");

/**
 * Classifies lexical rules and tails in the ELL(1) parser.
 * A lexical tail is the final position in a token, including through nested rule references,
 * ignoring predicates that consume no input.
 * At a lexical tail, an option or repetition can prefer to continue the token
 * when its entry and exit lookaheads overlap.
 */
package final class LexicalProperties
{
    private const(GrammarProperties) properties;

    private Nonterminal startSymbol;

    private Set!Nonterminal lexicalNonterminals;

    private Set!Nonterminal nonTailLexicalNonterminals;

    private bool valid_ = true;

    this(Grammar grammar, const(GrammarProperties) properties, Rule[] rulesByNonterminal,
        Flag!"parsesLexicalNonterminals" parsesLexicalNonterminals)
    in (rulesByNonterminal.length == grammar.nonterminals.length)
    {
        this.properties = properties;
        this.startSymbol = grammar.startSymbol;
        if (parsesLexicalNonterminals)
            return;

        auto starredNonterminals = grammar.starredNonterminals;
        auto rhsOccurrencesByLhs = createRhsOccurrencesByLhs(rulesByNonterminal);
        auto lexicalRoots = starredNonterminals.byKey
            .filter!(nonterminal => !this.properties.isPredicate(nonterminal))
            .array;
        Nonterminal[] nonTailRoots = null;

        this.lexicalNonterminals = rhsOccurrencesByLhs.reachableNonterminals(lexicalRoots);
        foreach (nonterminal; grammar.nonterminals)
        {
            auto rule = rulesByNonterminal[nonterminal.index];

            if (rule is null || this.properties.isPredicate(nonterminal))
                continue;
            if (isLexical(nonterminal))
            {
                checkLexicalRule(starredNonterminals, nonterminal, rule);
                nonTailRoots ~= nonTailRootsOf(rule);
            }
            else
                checkSyntaxRule(starredNonterminals, nonterminal, rhsOccurrencesByLhs[nonterminal.index]);
        }
        this.nonTailLexicalNonterminals = rhsOccurrencesByLhs.reachableNonterminals(nonTailRoots);
    }

    /**
     * Returns a sequence of RHS nonterminal occurrences for each LHS symbol index.
     * Within each sequence, the index is just a position.
     */
    private NonterminalOccurrence[][] createRhsOccurrencesByLhs(Rule[] rulesByNonterminal)
    {
        import std.algorithm : joiner;

        auto rhsOccurrencesByLhs = new NonterminalOccurrence[][rulesByNonterminal.length];

        foreach (lhs, rule; rulesByNonterminal)
            if (rule !is null)
                rhsOccurrencesByLhs[lhs] = rule.alternatives
                    .map!(alternative => alternative.rhs).joiner
                    .map!(node => NonterminalOccurrence(cast(Nonterminal) node.symbol, node))
                    .filter!(occurrence => occurrence.nonterminal !is null)
                    .filter!(occurrence => !this.properties.isPredicate(occurrence.nonterminal))
                    .array;
        return rhsOccurrencesByLhs;
    }

    private Nonterminal[] nonTailRootsOf(Rule rule)
    {
        Nonterminal[] nonTailRoots = null;

        foreach (alternative; rule.alternatives)
        {
            bool atTail = true;

            foreach_reverse (nonterminal; alternative.rhs.map!(node => cast(Nonterminal) node.symbol))
            {
                if (nonterminal !is null)
                {
                    if (this.properties.isPredicate(nonterminal))
                        continue;
                    if (!atTail)
                        nonTailRoots ~= nonterminal;
                }
                atTail = false;
            }
        }
        return nonTailRoots;
    }

    private void checkSyntaxRule(Set!Nonterminal starredNonterminals, Nonterminal nonterminal,
        NonterminalOccurrence[] rhsOccurrences)
    {
        foreach (occurrence; rhsOccurrences)
            if (isLexical(occurrence.nonterminal) && occurrence.nonterminal !in starredNonterminals)
                lexicalError(occurrence.node.position,
                    format!"nonterminal %s calls sub-token %s"(nonterminal, occurrence.nonterminal));
    }

    private void checkLexicalRule(Set!Nonterminal starredNonterminals, Nonterminal nonterminal, Rule rule)
    {
        if (nonterminal == this.startSymbol)
            lexicalError(rule.lhs.position,
                (nonterminal in starredNonterminals)
                    ? "start symbol must not be a token" : "start symbol must not be a sub-token");
        if (nonterminal in starredNonterminals && this.properties.isNullable(nonterminal))
            lexicalError(rule.lhs.position,
                format!"marked token %s is nullable"(nonterminal));
    }

    private void lexicalError(Position position, string message)
    {
        position.markError(message);
        this.valid_ = false;
    }

    bool crossesLexicalBoundary(Nonterminal lhs, Symbol rhs) const
    {
        return !isLexical(lhs) && isLexical(cast(Nonterminal) rhs);
    }

    bool isLexical(Nonterminal nonterminal) const
    {
        return nonterminal in this.lexicalNonterminals;
    }

    bool isLexicalTail(Nonterminal nonterminal) const
    {
        return isLexical(nonterminal) && nonterminal !in this.nonTailLexicalNonterminals;
    }

    bool valid() const
    {
        return this.valid_;
    }
}

private Set!Nonterminal reachableNonterminals(NonterminalOccurrence[][] rhsOccurrencesByLhs, Nonterminal[] roots)
{
    import std.range : empty, front, popFront;

    Set!Nonterminal reachable;

    while (!roots.empty)
    {
        auto nonterminal = roots.front;

        roots.popFront;
        if (nonterminal in reachable)
            continue;
        reachable.add(nonterminal);
        foreach (occurrence; rhsOccurrencesByLhs[nonterminal.index])
            roots ~= occurrence.nonterminal;
    }
    return reachable;
}

package Symbol symbol(Node node)
in (cast(Operator) node !is null || cast(SymbolNode) node !is null)
{
    if (auto operator = cast(Operator) node)
        return operator.rule.lhs.nonterminal;

    return (cast(SymbolNode) node).symbol;
}
