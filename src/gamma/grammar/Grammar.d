module gamma.grammar.Grammar;

import gamma.grammar.Nonterminal;
import gamma.grammar.Rule;
import gamma.grammar.Terminal;
import gamma.grammar.Visitor;
import set : Set;
import std.range;

public class Grammar
{
    private Nonterminal[] nonterminals_;

    private Terminal[] terminals_;

    private Rule[] rules_;

    private Nonterminal startSymbol_;

    private Set!Nonterminal starredNonterminals_;

    private bool isPlain_;

    public this(Nonterminal[] nonterminals, Terminal[] terminals, Rule[] rules, Nonterminal startSymbol,
        Set!Nonterminal starredNonterminals = Set!Nonterminal())
    {
        import gamma.grammar.SymbolNode : SymbolNode;
        import std.algorithm : all;

        this.nonterminals_ = nonterminals.dup;
        this.terminals_ = terminals.dup;
        this.rules_ = new Rule[nonterminals.length]; // null for abandoned nonterminals
        foreach (rule; rules)
            this.rules_[rule.alternatives.front.lhs.nonterminal.index] = rule;
        this.startSymbol_ = startSymbol;
        this.starredNonterminals_ = starredNonterminals.dup;
        this.isPlain_ = rules
            .all!(rule => rule.alternatives
                    .all!(alternative => alternative.rhs
                        .all!(node => cast(SymbolNode) node !is null)));
    }

    public void accept(Visitor visitor)
    {
        visitor.visit(this);
    }

    public inout(Nonterminal)[] nonterminals() inout
    {
        return this.nonterminals_;
    }

    public inout(Terminal)[] terminals() inout
    {
        return this.terminals_;
    }

    public Rule[] rules()
    {
        import std.algorithm : filter;
        import std.array : array;

        return this.rules_.filter!(rule => rule !is null).array;
    }

    public inout(Nonterminal) startSymbol() inout
    {
        return this.startSymbol_;
    }

    public Set!Nonterminal starredNonterminals() const
    {
        return this.starredNonterminals_.dup;
    }

    /**
     * Returns whether the grammar is plain.
     * A grammar is said to be plain if it has only terminals or nonterminals
     * (no EBNF expressions) on the right-hand sides of the rules.
     */
    public bool isPlain() const
    {
        return this.isPlain_;
    }

    public Nonterminal nonterminal(size_t index)
    {
        return this.nonterminals_[index];
    }

    public Terminal terminal(size_t index)
    {
        return this.terminals_[index];
    }

    public inout(Rule) ruleOf(const Nonterminal nonterminal) inout
    {
        return this.rules_[nonterminal.index];
    }
}
