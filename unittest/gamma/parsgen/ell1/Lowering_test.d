module gamma.parsgen.ell1.Lowering_test;

import gamma.grammar.hyper.EBNFConverter : convert;
import gamma.input.epsilang.fixture : fixture;
import gamma.parsgen.ell1.Analysis : Analysis;
import std.algorithm : sort;

@("lowered decisions map to original nested EBNF expressions")
unittest
{
    auto input = fixture;

    input.parse("S <+'ok': result>: { ['a'] 'b' ('c' | 'e') 'd' } 'x'. result = 'ok'.").pass;

    auto grammar = input.hyperGrammar.grammar;
    auto plain = grammar.convert;
    auto original = new Analysis(grammar, plain);
    auto lowered = new Analysis(plain);

    assert(original.valid && lowered.valid);
    foreach (rule; plain.rules)
    {
        auto nonterminal = rule.lhs.nonterminal;
        auto body = original.body(nonterminal);

        assert(original.first(nonterminal).sort == lowered.first(nonterminal).sort);
        assert(original.follow(nonterminal).sort == lowered.follow(nonterminal).sort);
        foreach (alternativeIndex, alternative; rule.alternatives)
        {
            auto expected = alternativeIndex < body.alternatives.length
                ? original.director(
                    body.alternatives[alternativeIndex]) : original.exitDirector(original.operatorOf(nonterminal));

            assert(expected.sort == lowered.director(alternative).sort);
            if (alternativeIndex < body.alternatives.length)
                foreach (nodeIndex, occurrence; rule.bodyRhs(alternative))
                    assert(original.follow(body.alternatives[alternativeIndex].rhs[nodeIndex]).sort
                            == lowered.follow(occurrence).sort);
        }
    }
}

@("converting a lowered grammar preserves EBNF metadata")
unittest
{
    import gamma.grammar.Rule : Rule;

    auto input = fixture;

    input.parse("S <+'ok': result>: A 'c'. A: { ['a'] ('b' | 'd') }. result = 'ok'.").pass;

    auto plain = input.hyperGrammar.plainHyperGrammar.grammar;
    auto converted = plain.convert;
    auto repetition = converted.rules[1];
    auto option = converted.rules[2];
    auto group = converted.rules[3];

    assert(repetition.lowering.kind == Rule.OperatorKind.repetition);
    assert(!repetition.lowering.inlineOperator);
    assert(option.lowering.kind == Rule.OperatorKind.option);
    assert(option.lowering.inlineOperator);
    assert(group.lowering.kind == Rule.OperatorKind.group);
    assert(group.lowering.inlineOperator);
    assert(repetition.exitAlternative.rhs.length == 0);
    assert(repetition.bodyRhs(repetition.alternatives[0]).length == 2);
}
