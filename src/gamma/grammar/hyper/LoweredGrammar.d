module gamma.grammar.hyper.LoweredGrammar;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import std.range : back, dropBackOne, empty;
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
    in (validLowering(grammar, operatorByNonterminal))
    {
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

    public bool isAnonymousOperator(const Nonterminal nonterminal) const
    {
        import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;

        return nonterminal in this.operatorByNonterminal
            && cast(const AnonymousNonterminal) nonterminal !is null;
    }

    public RestoredRule restoredRule(Rule rule) const
    in (rule !is null)
    {
        return RestoredRule(rule, operatorOf(rule.lhs.nonterminal));
    }

    public inout(RestoredRule) restoredRule(const Nonterminal nonterminal) inout
    in (this.grammar_.ruleOf(nonterminal) !is null)
    {
        return inout(RestoredRule)(this.grammar_.ruleOf(nonterminal), operatorOf(nonterminal));
    }
}

/**
 * A rule with accessors for processing its alternatives and body nodes, taking into account
 * the EBNF operator from which it may have been lowered.
 */
public struct RestoredRule
{
    private Rule rule;

    private Nullable!Operator operator;

    public inout(Alternative)[] entryAlternatives() inout
    {
        auto alternatives = this.rule.alternatives;

        return hasExit ? alternatives.dropBackOne : alternatives;
    }

    public inout(Node)[] bodyNodes(inout(Alternative) alternative) inout
    in (alternative !is null)
    in (!repeats || !alternative.rhs.empty)
    {
        inout(Node)[] nodes = null;

        nodes ~= repeats ? alternative.rhs.dropBackOne : alternative.rhs;
        return nodes;
    }

    public inout(Alternative) exitAlternative() inout
    in (hasExit)
    {
        return this.rule.alternatives.back;
    }

    public bool hasExit() const
    {
        return this.operator == Operator.option || this.operator == Operator.repetition;
    }

    public bool repeats() const
    {
        return this.operator == Operator.repetition;
    }
}

private bool validLowering(Grammar grammar, const Operator[const(Nonterminal)] operatorByNonterminal)
{
    foreach (nonterminal, operator; operatorByNonterminal)
    {
        auto rule = grammar.ruleOf(nonterminal);

        if (rule !is null && !validLowering(rule, operator))
            return false;
    }
    return true;
}

private bool validLowering(Rule rule, Operator operator)
in (rule !is null)
{
    import gamma.grammar.SymbolNode : SymbolNode;

    if (operator != Operator.option && operator != Operator.repetition)
        return true;

    auto alternatives = rule.alternatives;

    if (alternatives.length <= 1 || !alternatives.back.rhs.empty)
        return false;

    if (operator == Operator.repetition)
    {
        const nonterminal = rule.lhs.nonterminal;

        foreach (alternative; alternatives.dropBackOne)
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
