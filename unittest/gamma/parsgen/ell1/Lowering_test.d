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
    import gamma.grammar.hyper.GrammarDiff : diff;
    import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;
    import std.range : empty, front;

    auto input = fixture;

    input.parse("S <+'ok': result>: A 'c'. A: { ['a'] ('b' | 'd') }. result = 'ok'.").pass;

    auto plain = input.hyperGrammar.plainHyperGrammar.grammar;
    auto converted = plain.convert;
    auto analysis = new Analysis(plain, converted);
    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "A c");
        rule("A", "_3 _4 A");
        rule("A");
        rule("_3", "a");
        rule("_3");
        rule("_4", "b");
        rule("_4", "d");
        nonterminal("_2");
        repetition("A");
        option("_3");
        group("_4");
    }
    auto expected = builder.grammar;
    const difference = diff(converted, expected);

    assert(difference.empty, difference);
    assert(analysis.valid);
    foreach (ruleIndex, rule; converted.rules)
        assert(rule.lowering == expected.rules[ruleIndex].lowering);

    auto repetition = converted.rules[1];

    assert(repetition.exitAlternative.rhs.empty);
    assert(repetition.bodyRhs(repetition.alternatives.front).length == 2);
    assert(analysis.director(plain.rules[1].alternatives.front).length == 3);
}

@("lowered rule body queries preserve qualifiers and copy their arrays")
unittest
{
    import gamma.grammar.Alternative : Alternative;
    import gamma.grammar.Node : Node;
    import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;
    import std.range : front;

    TestGrammarBuilder builder;

    with (builder)
    {
        rule("S", "a S");
        rule("S");
        repetition("S");
    }
    auto grammar = builder.grammar;
    auto rule = grammar.ruleOf(grammar.startSymbol);
    const readOnlyRule = rule;
    auto readOnlyAlternatives = readOnlyRule.bodyAlternatives;
    auto readOnlyOccurrences = readOnlyRule.bodyRhs(readOnlyAlternatives.front);
    auto alternatives = rule.bodyAlternatives;
    auto occurrences = rule.bodyRhs(alternatives.front);

    static assert(is(typeof(readOnlyAlternatives) == const(Alternative)[]));
    static assert(is(typeof(readOnlyOccurrences) == const(Node)[]));
    static assert(is(typeof(alternatives) == Alternative[]));
    static assert(is(typeof(occurrences) == Node[]));
    assert(readOnlyAlternatives.front is alternatives.front);
    assert(readOnlyOccurrences.front is occurrences.front);

    alternatives.front = null;
    occurrences.front = null;

    assert(rule.bodyAlternatives.front is readOnlyAlternatives.front);
    assert(rule.bodyRhs(rule.bodyAlternatives.front).front is readOnlyOccurrences.front);
}
