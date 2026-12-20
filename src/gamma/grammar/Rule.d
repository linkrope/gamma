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
    in (!alternatives.empty && validLowering(alternatives, lowering))
    {
        auto nonterminal = alternatives.front.lhs.nonterminal;

        foreach (alternative; alternatives)
        {
            assert(alternative.lhs.nonterminal == nonterminal);
        }
        this.alternatives_ = alternatives.dup;
        this.lowering_ = lowering;
    }

    private static bool validLowering(Alternative[] alternatives, Lowering lowering)
    {
        if (lowering.kind != OperatorKind.option && lowering.kind != OperatorKind.repetition)
            return true;
        if (alternatives.length < 2 || !alternatives.back.rhs.empty)
            return false;
        if (lowering.kind == OperatorKind.repetition)
        {
            auto nonterminal = alternatives.front.lhs.nonterminal;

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
    public inout(Alternative)[] bodyAlternatives() inout
    {
        inout(Alternative)[] alternatives = null;

        alternatives ~= hasExit ? this.alternatives_[0 .. $ - 1] : this.alternatives_;
        return alternatives;
    }

    /** Returns the original body occurrences, excluding generated continuation. */
    public auto bodyRhs(inout(Alternative) alternative) inout
    in
    {
        import std.algorithm : canFind;

        assert(this.alternatives_.canFind!(candidate => candidate is alternative));
        assert(!hasExit || alternative !is exitAlternative);
    }
    do
    {
        import gamma.grammar.Node : Node;

        inout(Node)[] occurrences = null;

        occurrences ~= repeats ? alternative.rhs[0 .. $ - 1] : alternative.rhs;
        return occurrences;
    }

    public inout(Alternative) exitAlternative() inout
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
