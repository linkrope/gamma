module gamma.grammar.hyper.TestLoweredGrammarBuilder;

import gamma.grammar.GrammarBuilder : GrammarBuilder;
import gamma.grammar.hyper.AnonymousNonterminal : AnonymousNonterminal;
import gamma.grammar.hyper.LoweredGrammar : LoweredGrammar, OperatorKind;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.TestGrammarBuilder : buildTestGrammar, RuleText, symbol, TestGrammarVocabulary;
import std.format : format;

/** Declares lowered EBNF rules with their generated exits and recursive suffixes. */
struct TestLoweredGrammarBuilder
{
    mixin TestGrammarVocabulary;

    private OperatorKind[string] operatorKindByName;

    public void group(string name)
    {
        this.operatorKindByName[name] = OperatorKind.group;
    }

    public void option(string name)
    {
        this.operatorKindByName[name] = OperatorKind.option;
    }

    public void repetition(string name)
    {
        this.operatorKindByName[name] = OperatorKind.repetition;
    }

    public LoweredGrammar loweredGrammar()
    {
        auto grammar = buildTestGrammar(this.rules, this.nonterminalNames, this.starredNonterminalNames,
            &buildTestNonterminal);
        OperatorKind[Nonterminal] operatorByNonterminal = null;

        foreach (name, kind; this.operatorKindByName)
        {
            auto nonterminal = cast(Nonterminal) grammar.symbol(name);

            assert(nonterminal !is null && grammar.ruleOf(nonterminal) !is null,
                format!"undefined lowered operator '%s'"(name));
            operatorByNonterminal[nonterminal] = kind;
        }
        return LoweredGrammar(grammar, operatorByNonterminal);
    }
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
