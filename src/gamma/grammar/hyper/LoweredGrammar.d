module gamma.grammar.hyper.LoweredGrammar;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.Rule : Rule;
import std.range : back, empty;

public enum OperatorKind
{
    none,
    group,
    option,
    repetition,
}

/** Bundles a plain grammar with the operators from which its rules were lowered. */
public struct LoweredGrammar
{
    alias grammar this;

    private Grammar grammar_;
    private OperatorKind[Nonterminal] operatorByNonterminal;

    public this(Grammar grammar, OperatorKind[Nonterminal] operatorByNonterminal = null)
    in (grammar !is null && grammar.isPlain)
    {
        foreach (nonterminal, kind; operatorByNonterminal)
        {
            auto rule = grammar.ruleOf(nonterminal);

            assert(rule !is null && rule.lhs.nonterminal is nonterminal);
            assert(kind != OperatorKind.none && validLowering(rule, kind));
        }
        this.grammar_ = grammar;
        this.operatorByNonterminal = operatorByNonterminal.dup;
    }

    public inout(Grammar) grammar() inout
    {
        return this.grammar_;
    }

    public OperatorKind kindOf(const Nonterminal nonterminal) const
    {
        return this.operatorByNonterminal.get(nonterminal, OperatorKind.none);
    }

    public bool isInlineOperator(const Nonterminal nonterminal) const
    {
        return kindOf(nonterminal) != OperatorKind.none && cast(const AnonymousNonterminal) nonterminal !is null;
    }

    public RuleBody body(Rule rule) const
    in (rule !is null && this.grammar_.ruleOf(rule.lhs.nonterminal) is rule)
    {
        return RuleBody(rule, kindOf(rule.lhs.nonterminal));
    }

    public const(Alternative) exitAlternative(const Nonterminal nonterminal) const
    {
        auto rule = this.grammar_.ruleOf(nonterminal);

        return rule !is null && hasExit(kindOf(nonterminal)) ? rule.alternatives.back : null;
    }
}

/** Provides the original body of a rule before EBNF lowering. */
public struct RuleBody
{
    private Rule rule;
    private OperatorKind kind;

    public bool hasExit() const
    {
        return .hasExit(this.kind);
    }

    public bool repeats() const
    {
        return this.kind == OperatorKind.repetition;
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

private bool hasExit(OperatorKind kind)
{
    return kind == OperatorKind.option || kind == OperatorKind.repetition;
}

private bool validLowering(Rule rule, OperatorKind kind)
{
    import gamma.grammar.SymbolNode : SymbolNode;

    if (kind != OperatorKind.option && kind != OperatorKind.repetition)
        return true;

    auto alternatives = rule.alternatives;

    if (alternatives.length < 2 || !alternatives.back.rhs.empty)
        return false;
    if (kind == OperatorKind.repetition)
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
