module gamma.grammar.hyper.TestEBNFGrammarBuilder;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarBuilder : GrammarBuilder;
import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;
import gamma.grammar.hyper.Group : Group;
import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;
import gamma.grammar.hyper.Operator : Operator;
import gamma.grammar.hyper.Option : Option;
import gamma.grammar.hyper.Repetition : Repetition;
import gamma.grammar.hyper.RepetitionAlternative : RepetitionAlternative;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.TestGrammarBuilder : buildTestGrammar, RuleText, TestGrammarVocabulary;
import gamma.util.Position : Position;

/**
 * Declares EBNF bodies separately by name, without implicit exits or recursive suffixes.
 */
struct TestEBNFGrammarBuilder
{
    mixin TestGrammarVocabulary;

    private Operator function(Rule, Position)[string] operatorByName;

    public void group(string name)
    {
        this.operatorByName[name] = (Rule rule, Position position) => cast(Operator) new Group(null, rule, position);
    }

    public void option(string name)
    {
        this.operatorByName[name] = (Rule rule, Position position) =>
            cast(Operator) new Option(null, rule, null, position);
    }

    public void repetition(string name)
    {
        this.operatorByName[name] = &buildRepetition;
    }

    public Grammar grammar()
    {
        auto bodies = buildTestGrammar(this.rules, this.nonterminalNames, this.starredNonterminalNames,
            &buildTestNonterminal);
        auto nonterminals = bodies.nonterminals.dup;

        Rule[] rules = null;

        foreach (body; bodies.rules)
        {
            auto nonterminal = body.lhs.nonterminal;

            if (cast(AnonymousNonterminal) nonterminal && nonterminal.toString in this.operatorByName)
                continue;
            if (nonterminal.toString in this.operatorByName)
            {
                auto lhs = new HyperLhsNode(nonterminal, null, null, body.lhs.position);

                rules ~= new Rule([
                    new Alternative(lhs, [buildOperator(bodies, nonterminals, nonterminal, body.lhs.position)],
                        body.lhs.position)
                ]);
            }
            else
                rules ~= buildRule(bodies, nonterminals, body, nonterminal);
        }
        return new Grammar(nonterminals, bodies.terminals, rules, bodies.startSymbol, bodies.starredNonterminals);
    }

    private Operator buildOperator(Grammar bodies, ref Nonterminal[] nonterminals, Nonterminal nonterminal,
        Position position)
    {
        auto factory = this.operatorByName[nonterminal.toString];
        auto target = nonterminal;

        if (!cast(AnonymousNonterminal) nonterminal)
        {
            target = new AnonymousNonterminal(nonterminals.length);
            nonterminals ~= target;
        }
        return factory(buildRule(bodies, nonterminals, bodies.ruleOf(nonterminal), target), position);
    }

    private Rule buildRule(Grammar bodies, ref Nonterminal[] nonterminals, Rule body, Nonterminal target)
    {
        Alternative[] alternatives = null;

        foreach (alternative; body.alternatives)
        {
            Node[] nodes = null;

            foreach (node; alternative.rhs)
            {
                auto occurrence = cast(SymbolNode) node;

                assert(occurrence !is null);
                auto child = cast(AnonymousNonterminal) occurrence.symbol;

                nodes ~= child !is null && child.toString in this.operatorByName
                    ? buildOperator(bodies, nonterminals, child, node.position) : node;
            }
            auto lhs = new HyperLhsNode(target, null, null, alternative.lhs.position);

            alternatives ~= new Alternative(lhs, nodes, alternative.position);
        }
        return new Rule(alternatives);
    }

}

private Operator buildRepetition(Rule body, Position position)
{
    Alternative[] alternatives = null;

    foreach (alternative; body.alternatives)
        alternatives ~= new RepetitionAlternative(alternative.lhs, alternative.rhs, null, alternative.position);
    return new Repetition(null, new Rule(alternatives), null, position);
}

private Nonterminal buildTestNonterminal(ref GrammarBuilder builder, string name)
{
    import std.algorithm : startsWith;

    if (!name.startsWith("_"))
        return builder.buildNonterminal(name);
    if (auto existing = name in builder.nonterminalMap)
        return *existing;

    auto nonterminal = new TestAnonymousNonterminal(name, builder.nonterminals.length);

    builder.nonterminalMap[name] = nonterminal;
    builder.nonterminals ~= nonterminal;
    builder.alternativesMap ~= null;
    return nonterminal;
}

/** Preserves the fixture's anonymous name independently of declaration order. */
private class TestAnonymousNonterminal : AnonymousNonterminal
{
    private string name;

    this(string name, size_t index)
    {
        super(index);
        this.name = name;
    }

    override string toString() const @safe nothrow
    {
        return this.name;
    }
}
