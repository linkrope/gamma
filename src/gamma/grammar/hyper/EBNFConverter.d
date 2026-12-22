module gamma.grammar.hyper.EBNFConverter;

import gamma.grammar.Alternative;
import gamma.grammar.Grammar;
import gamma.grammar.hyper.Group;
import gamma.grammar.hyper.HyperLhsNode;
import gamma.grammar.hyper.HyperSymbolNode;
import gamma.grammar.hyper.HyperVisitor;
import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar, Operator;
import gamma.grammar.hyper.Option;
import gamma.grammar.hyper.Repetition;
import gamma.grammar.hyper.RepetitionAlternative;
import gamma.grammar.LhsNode;
import gamma.grammar.Node;
import gamma.grammar.Nonterminal;
import gamma.grammar.Rule;
import gamma.grammar.SymbolNode;
import gamma.grammar.Terminal;
import set : Set;
import std.algorithm : each;
import std.range;

public LoweredGrammar convert(Grammar grammar)
in (grammar !is null)
out (convertedGrammar; convertedGrammar.grammar.isPlain)
{
    auto visitor = new EBNFConverter;

    visitor.visit(grammar);
    return LoweredGrammar(visitor.grammar, visitor.operatorByNonterminal);
}

// TODO: check position for additional empty alternatives and right recursion
private class EBNFConverter : HyperVisitor
{
    Nonterminal[] nonterminals;

    Terminal[] terminals;

    Alternative[] alternatives;

    Nonterminal startSymbol;

    Set!Nonterminal starredNonterminals;

    LhsNode[] lhsStack;

    Node[][] rhsStack;

    Nonterminal[Nonterminal] effectiveNonterminal_;

    Operator[const(Nonterminal)] operatorByNonterminal;

    void visit(Grammar grammar)
    in (grammar !is null)
    {
        this.nonterminals = grammar.nonterminals;
        this.terminals = grammar.terminals;
        this.alternatives = null;
        this.startSymbol = grammar.startSymbol;
        this.starredNonterminals = grammar.starredNonterminals;
        grammar.rules.each!(rule => rule.accept(this));
    }

    void visit(Alternative alternative)
    {
        this.rhsStack ~= null;
        alternative.rhs.each!(node => node.accept(this));
        if (!alternative.isInlinedOperator)
        {
            auto lhs = this.effectiveLhs(alternative.lhs);

            this.alternatives ~= new Alternative(lhs, this.rhsStack.back, alternative.position);
        }
        this.rhsStack.popBack;
    }

    void visit(SymbolNode symbolNode)
    {
        this.rhsStack.back ~= symbolNode;
    }

    void visit(Rule rule)
    {
        import gamma.grammar.hyper.Operator : directNamedOperator;

        if (auto operator = rule.directNamedOperator)
        {
            auto innerNonterminal = operator.rule.lhs.nonterminal;

            this.effectiveNonterminal_[innerNonterminal] = rule.lhs.nonterminal;
            scope (exit)
                this.effectiveNonterminal_.remove(innerNonterminal);

            this.rhsStack ~= null;
            operator.accept(this);
            this.rhsStack.popBack;
            return;
        }
        this.lhsStack ~= rule.lhs;
        rule.alternatives.each!(alternative => alternative.accept(this));
        this.lhsStack.popBack;
    }

    void visit(Group group)
    {
        auto nonterminal = this.effectiveNonterminal(group.rule.lhs.nonterminal);

        this.operatorByNonterminal[nonterminal] = Operator.group;
        this.rhsStack.back ~= new HyperSymbolNode(nonterminal, group.params, group.position);
        group.rule.accept(this);
    }

    void visit(Option option)
    {
        auto nonterminal = this.effectiveNonterminal(option.rule.lhs.nonterminal);

        this.operatorByNonterminal[nonterminal] = Operator.option;
        this.rhsStack.back ~= new HyperSymbolNode(nonterminal, option.params, option.position);
        option.rule.accept(this);

        auto signature = (cast(HyperLhsNode) option.rule.alternatives.front.lhs).signature;
        auto lhsNode = new HyperLhsNode(nonterminal, signature, option.endParams, option.position);

        this.alternatives ~= new Alternative(lhsNode, null, option.position);
    }

    void visit(Repetition repetition)
    {
        auto nonterminal = this.effectiveNonterminal(repetition.rule.lhs.nonterminal);

        this.operatorByNonterminal[nonterminal] = Operator.repetition;
        this.rhsStack.back ~= new HyperSymbolNode(nonterminal, repetition.params, repetition.position);
        repetition.rule.accept(this);

        auto signature = (cast(HyperLhsNode) repetition.rule.alternatives.front.lhs).signature;
        auto lhsNode = new HyperLhsNode(nonterminal, signature, repetition.endParams, repetition.position);

        this.alternatives ~= new Alternative(lhsNode, null, repetition.position);
    }

    void visit(RepetitionAlternative alternative)
    {
        this.rhsStack ~= null;
        alternative.rhs.each!(node => node.accept(this));

        auto nonterminal = this.effectiveNonterminal(this.lhsStack.back.nonterminal);

        SymbolNode symbolNode = new HyperSymbolNode(nonterminal, alternative.params, alternative.position);
        Node[] rhs = this.rhsStack.back ~ symbolNode;

        this.alternatives ~= new Alternative(this.effectiveLhs(alternative.lhs), rhs, alternative.position);
        this.rhsStack.popBack;
    }

    private Nonterminal effectiveNonterminal(Nonterminal nonterminal)
    {
        return this.effectiveNonterminal_.get(nonterminal, nonterminal);
    }

    private LhsNode effectiveLhs(LhsNode lhs)
    {
        auto nonterminal = this.effectiveNonterminal(lhs.nonterminal);

        if (nonterminal is lhs.nonterminal)
            return lhs;
        if (auto hyperLhs = cast(HyperLhsNode) lhs)
            return new HyperLhsNode(nonterminal, hyperLhs.signature, hyperLhs.params, lhs.position);
        return new LhsNode(nonterminal, lhs.position);
    }

    Grammar grammar()
    {
        import std.algorithm : filter;
        import std.array : array;

        Rule[] rules;

        foreach (nonterminal; this.nonterminals)
        {
            auto alternatives = this.alternatives
                .filter!(alternative => alternative.lhs.nonterminal == nonterminal);

            if (!alternatives.empty)
                rules ~= new Rule(alternatives.array);
        }

        return new Grammar(this.nonterminals, this.terminals, rules, this.startSymbol, this.starredNonterminals);
    }
}

private bool isInlinedOperator(Alternative alternative)
{
    import gamma.grammar.hyper.Operator : Operator;

    if (alternative.rhs.length != 1)
        return false;

    auto operator = cast(Operator) alternative.rhs.front;

    return operator !is null && operator.rule.lhs.nonterminal == alternative.lhs.nonterminal;
}
