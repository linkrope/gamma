module gamma.grammar.hyper.LoweredGrammar;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import std.range : back, empty;
import std.typecons : Nullable;

public enum Operator
{
    group,
    option,
    repetition,
}

/**
 * Bundles a plain grammar with the operators from which its rules were lowered.
 */
public struct LoweredGrammar
{
    alias grammar this;

    private Grammar grammar_;

    private Operator[const(Nonterminal)] operatorByNonterminal;

    public this(Grammar grammar, Operator[const(Nonterminal)] operatorByNonterminal = null)
    in (grammar !is null && grammar.isPlain)
    {
        foreach (nonterminal, operator; operatorByNonterminal)
        {
            auto rule = grammar.ruleOf(nonterminal);

            assert(rule !is null && rule.lhs.nonterminal is nonterminal);
            assert(validLowering(rule, operator));
        }
        this.grammar_ = grammar;
        this.operatorByNonterminal = operatorByNonterminal.dup;
    }

    public inout(Grammar) grammar() inout
    {
        return this.grammar_;
    }

    public Nullable!Operator operatorOf(const Nonterminal nonterminal) const
    {
        if (const operator = nonterminal in this.operatorByNonterminal)
            return Nullable!Operator(*operator);
        return Nullable!Operator();
    }

    public bool isInlineOperator(const Nonterminal nonterminal) const
    {
        return nonterminal in this.operatorByNonterminal && cast(const AnonymousNonterminal) nonterminal !is null;
    }

    public RuleBody body(Rule rule) const
    in (rule !is null && this.grammar_.ruleOf(rule.lhs.nonterminal) is rule)
    {
        return RuleBody(rule, operatorOf(rule.lhs.nonterminal));
    }

    public const(Alternative) exitAlternative(const Nonterminal nonterminal) const
    {
        auto rule = this.grammar_.ruleOf(nonterminal);

        return rule !is null && hasExit(operatorOf(nonterminal)) ? rule.alternatives.back : null;
    }
}

/**
 * Provides the original body of a rule before EBNF lowering.
 */
public struct RuleBody
{
    private Rule rule;

    private Nullable!Operator operator;

    public bool hasExit() const
    {
        return .hasExit(this.operator);
    }

    public bool repeats() const
    {
        return this.operator == Operator.repetition;
    }

    public inout(Alternative)[] alternatives() inout
    {
        auto alternatives = this.rule.alternatives;

        return hasExit ? alternatives[0 .. $ - 1] : alternatives;
    }

    public inout(Node)[] rhs(inout(Alternative) alternative) inout
    in
    {
        import std.algorithm : canFind;

        assert(this.rule.alternatives.canFind!(candidate => candidate is alternative));
        assert(!hasExit || alternative !is exitAlternative);
    }
    do
    {
        inout(Node)[] occurrences = null;

        occurrences ~= repeats ? alternative.rhs[0 .. $ - 1] : alternative.rhs;
        return occurrences;
    }

    public inout(Alternative) exitAlternative() inout
    in (hasExit)
    {
        return this.rule.alternatives.back;
    }
}

private bool hasExit(Nullable!Operator operator)
{
    return operator == Operator.option || operator == Operator.repetition;
}

private bool validLowering(Rule rule, Operator operator)
{
    import gamma.grammar.SymbolNode : SymbolNode;

    if (operator != Operator.option && operator != Operator.repetition)
        return true;

    auto alternatives = rule.alternatives;

    if (alternatives.length < 2 || !alternatives.back.rhs.empty)
        return false;
    if (operator == Operator.repetition)
    {
        auto nonterminal = rule.lhs.nonterminal;

        foreach (alternative; alternatives[0 .. $ - 1])
        {
            if (alternative.rhs.empty)
                return false;

            auto continuation = cast(SymbolNode) alternative.rhs.back;

            if (continuation is null || continuation.symbol !is nonterminal)
                return false;
        }
    }
    return true;
}
