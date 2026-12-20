module gamma.grammar.Rule;

import gamma.grammar.Alternative;
import gamma.grammar.LhsNode;
import gamma.grammar.SymbolNode;
import gamma.grammar.Visitor;
import std.range;
import std.typecons : Flag;

public class Rule
{
    /** Describes the EBNF operator represented by a lowered rule. */
    public enum OperatorKind
    {
        none,
        group,
        option,
        repetition,
    }

    /** Identifies generated exits and recursive suffixes by the lowering convention. */
    public struct Lowering
    {
        OperatorKind kind;
        Flag!"inlineOperator" inlineOperator;
    }

    private Alternative[] alternatives_;

    private Lowering lowering_;

    invariant (!alternatives_.empty);

    /**
     * @param alternatives
     *            the non-empty list of alternatives, all with the same nonterminal on the left-hand side
     *
     * @precondition the given list is not empty and all alternatives have the same nonterminal on the left-hand side
     */
    public this(Alternative[] alternatives, Lowering lowering = Lowering())
    in (!alternatives.empty)
    {
        auto nonterminal = alternatives.front.lhs.nonterminal;

        foreach (alternative; alternatives)
        {
            assert(alternative.lhs.nonterminal == nonterminal);
        }
        this.alternatives_ = alternatives.dup;
        this.lowering_ = lowering;
        if (hasExit)
        {
            assert(alternatives.length > 1 && alternatives.back.rhs.empty);
            if (repeats)
                foreach (alternative; bodyAlternatives)
                {
                    assert(!alternative.rhs.empty);
                    auto continuation = cast(SymbolNode) alternative.rhs.back;

                    assert(continuation !is null && continuation.symbol is nonterminal);
                }
        }
    }

    public Lowering lowering() const
    {
        return this.lowering_;
    }

    public bool hasExit() const
    {
        return this.lowering_.kind == OperatorKind.option || repeats;
    }

    public bool repeats() const
    {
        return this.lowering_.kind == OperatorKind.repetition;
    }

    /** Returns the alternatives corresponding to the original operator body. */
    public Alternative[] bodyAlternatives()
    {
        return (hasExit ? this.alternatives_[0 .. $ - 1] : this.alternatives_).dup;
    }

    /** Returns the original body occurrences, excluding generated continuation. */
    public auto bodyRhs(Alternative alternative)
    in (!hasExit || alternative !is exitAlternative)
    {
        return (repeats ? alternative.rhs[0 .. $ - 1] : alternative.rhs).dup;
    }

    public Alternative exitAlternative()
    in (hasExit)
    {
        return this.alternatives_.back;
    }

    public void accept(Visitor visitor)
    {
        visitor.visit(this);
    }

    public LhsNode lhs()
    {
        return this.alternatives_.front.lhs;
    }

    public Alternative[] alternatives()
    {
        return this.alternatives_;
    }
}
