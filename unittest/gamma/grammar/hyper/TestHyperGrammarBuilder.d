module gamma.grammar.hyper.TestHyperGrammarBuilder;

import gamma.grammar.affixes.Composite;
import gamma.grammar.affixes.Direction;
import gamma.grammar.affixes.Signature;
import gamma.grammar.affixes.Term;
import gamma.grammar.affixes.Variable;
import gamma.grammar.Alternative;
import gamma.grammar.Grammar;
import gamma.grammar.GrammarBuilder;
import gamma.grammar.hyper.AnonymousNonterminal;
import gamma.grammar.hyper.HyperGrammar : HyperGrammar;
import gamma.grammar.hyper.HyperLhsNode;
import gamma.grammar.hyper.HyperSymbolNode;
import gamma.grammar.hyper.Operator;
import gamma.grammar.hyper.Params;
import gamma.grammar.LhsNode;
import gamma.grammar.Node;
import gamma.grammar.Nonterminal;
import gamma.grammar.Rule;
import gamma.grammar.SymbolNode;
import gamma.grammar.TestGrammarBuilder;
import gamma.util.Position;
import io : UndefPos;
import std.exception : enforce;
import std.format : format;
import std.range;
import std.typecons : Nullable, nullable, Tuple;

struct TestHyperGrammarBuilder
{
    mixin TestGrammarVocabulary;

    private string[string] signatureTextByName = null;

    private OperatorKind[string] operatorKindByName = null;

    void group(string name)
    {
        this.operatorKindByName[name] = OperatorKind.group;
    }

    void option(string name)
    {
        this.operatorKindByName[name] = OperatorKind.option;
    }

    void repetition(string name)
    {
        this.operatorKindByName[name] = OperatorKind.repetition;
    }

    void signature(string name, string signatureText)
    in (name !in this.signatureTextByName, format!"repeated signature for %s"(name))
    {
        this.signatureTextByName[name] = signatureText;
    }

    Grammar grammar()
    {
        auto builder = new HyperGrammarBuilder(this.operatorKindByName);

        return buildGrammar(builder);
    }

    HyperGrammar hyperGrammar()
    {
        auto builder = new HyperGrammarBuilder(this.operatorKindByName);

        return buildHyperGrammar(builder);
    }

    Grammar metaGrammar()
    {
        auto builder = new HyperGrammarBuilder(this.operatorKindByName);

        buildHyperGrammar(builder);
        return builder.metaGrammarBuilder.buildGrammar(startSymbol: null);
    }

    private HyperGrammar buildHyperGrammar(HyperGrammarBuilder builder)
    {
        import gamma.grammar.hyper.HyperGrammar : buildHyperGrammar;

        auto grammar = buildGrammar(builder);
        auto hyperGrammar = buildHyperGrammar(grammar, builder.terms);

        assert(hyperGrammar !is null, "invalid hyper grammar or affix flow");
        return hyperGrammar;
    }

    private Grammar buildGrammar(HyperGrammarBuilder builder)
    {
        return builder.build(this.rules, this.starredNonterminalNames, this.signatureTextByName, this.nonterminalNames);
    }
}

private enum OperatorKind
{
    group,
    option,
    repetition,
}

private alias InferredMetaAlternative = Tuple!(Nonterminal[], "childDomains", Alternative, "alternative");

private class HyperGrammarBuilder
{
    GrammarBuilder hyperGrammarBuilder;

    GrammarBuilder metaGrammarBuilder;

    Signature[string] signatureByName = null;

    InferredMetaAlternative[string] metaAlternativeByName = null;

    Term[][] terms = null;

    private OperatorKind[string] operatorKindByName;

    this(OperatorKind[string] operatorKindByName)
    {
        this.operatorKindByName = operatorKindByName;
    }

    Grammar build(RuleText[] input,
        string[] starredNonterminalNames, string[string] signatureTextByName, string[] nonterminalNames)
    in (!input.empty, "no rules were supplied")
    {
        readSignatures(signatureTextByName);

        auto alternative = parseRule(input.front);
        auto start = alternative.lhs.nonterminal;

        this.hyperGrammarBuilder.add(alternative);
        foreach (text; input.drop(1))
            this.hyperGrammarBuilder.add(parseRule(text));
        foreach (name; nonterminalNames)
            buildNonterminal(name);
        this.hyperGrammarBuilder.starNonterminals(starredNonterminalNames);

        auto grammar = this.hyperGrammarBuilder.buildGrammar(start);

        if (this.operatorKindByName.empty)
            return grammar;
        return embedOperators(grammar);
    }

    private Nonterminal buildNonterminal(string name)
    {
        import std.algorithm : startsWith;

        if (!name.startsWith("_") || name !in this.operatorKindByName)
            return this.hyperGrammarBuilder.buildNonterminal(name);
        if (auto existing = name in this.hyperGrammarBuilder.nonterminalMap)
            return *existing;

        auto nonterminal = new TestAnonymousNonterminal(name, this.hyperGrammarBuilder.nonterminals.length);

        this.hyperGrammarBuilder.nonterminalMap[name] = nonterminal;
        this.hyperGrammarBuilder.nonterminals ~= nonterminal;
        this.hyperGrammarBuilder.alternativesMap ~= null;
        return nonterminal;
    }

    private Grammar embedOperators(Grammar bodies)
    {
        auto nonterminals = bodies.nonterminals.dup;
        Rule[] rules = null;

        foreach (body; bodies.rules)
        {
            auto nonterminal = body.lhs.nonterminal;

            if (cast(TestAnonymousNonterminal) nonterminal)
                continue;
            if (nonterminal.toString in this.operatorKindByName)
            {
                auto operator = buildOperator(bodies, nonterminals, nonterminal, body.lhs.position);

                rules ~= new Rule([new Alternative(body.lhs, [operator], body.lhs.position)]);
            }
            else
                rules ~= embedOperators(bodies, nonterminals, body, nonterminal);
        }
        return new Grammar(nonterminals, bodies.terminals, rules, bodies.startSymbol, bodies.starredNonterminals);
    }

    private Rule embedOperators(Grammar bodies, ref Nonterminal[] nonterminals, Rule body, Nonterminal target)
    {
        Alternative[] alternatives = null;

        foreach (alternative; body.alternatives)
        {
            Node[] rhs = null;

            foreach (node; alternative.rhs)
            {
                auto occurrence = cast(SymbolNode) node;

                assert(occurrence !is null);

                auto child = cast(TestAnonymousNonterminal) occurrence.symbol;

                rhs ~= child is null ? node : buildOperator(bodies, nonterminals, child, node.position);
            }
            auto lhs = alternative.lhs;

            if (lhs.nonterminal !is target)
                lhs = new HyperLhsNode(target, null, null, lhs.position);
            alternatives ~= new Alternative(lhs, rhs, alternative.position);
        }
        return new Rule(alternatives);
    }

    private Operator buildOperator(Grammar bodies, ref Nonterminal[] nonterminals, Nonterminal nonterminal,
        Position position)
    {
        import gamma.grammar.hyper.Group : Group;
        import gamma.grammar.hyper.Option : Option;
        import gamma.grammar.hyper.Repetition : Repetition;
        import gamma.grammar.hyper.RepetitionAlternative : RepetitionAlternative;

        auto target = nonterminal;

        if (!cast(TestAnonymousNonterminal) nonterminal)
        {
            target = new AnonymousNonterminal(nonterminals.length);
            nonterminals ~= target;
        }
        auto body = embedOperators(bodies, nonterminals, bodies.ruleOf(nonterminal), target);

        final switch (this.operatorKindByName[nonterminal.toString])
        {
            case OperatorKind.group:
                return new Group(null, body, position);
            case OperatorKind.option:
                return new Option(null, body, null, position);
            case OperatorKind.repetition:
                Alternative[] alternatives = null;

                foreach (alternative; body.alternatives)
                    alternatives ~= new RepetitionAlternative(alternative.lhs, alternative.rhs, null, alternative
                            .position);
                return new Repetition(null, new Rule(alternatives), null, position);
        }
    }

    private void readSignatures(string[string] signatureTextByName)
    {
        foreach (name, signatureText; signatureTextByName)
        {
            try
                this.signatureByName[name] = parseSignature(signatureText);
            catch (Exception error)
                assert(0, format!"signature %s\n%s"(name, error.msg));
        }
    }

    private Signature parseSignature(string signatureText)
    {
        auto lexer = TestGrammarLexer(signatureText);
        Direction[] directions = null;
        Nonterminal[] domains = null;
        const position = lexer.position;

        enforce(lexer.front.text == "<",
            format!"expected '<'\n%s"(lexer.position));

        do
        {
            lexer.popFront;

            if (lexer.front.text == "+")
                directions ~= Direction.output;
            else if (lexer.front.text == "-")
                directions ~= Direction.input;
            else
                throw new Exception(format!"expected '+' or '-'\n%s"(lexer.position));
            lexer.popFront;

            const domain = lexer.front;

            enforce(domain.isNonterminal,
                format!"expected a meta domain\n%s"(lexer.position));

            lexer.popFront;
            domains ~= this.metaGrammarBuilder.buildNonterminal(domain.text);
        }
        while (lexer.front.text == ",");

        enforce(lexer.front.text == ">",
            format!"expected '>'\n%s"(lexer.position));

        lexer.popFront;

        enforce(lexer.empty,
            format!"unexpected input\n%s"(lexer.position));

        return new Signature(directions, domains, position);
    }

    private Alternative parseRule(RuleText text)
    {
        HyperLhsNode lhs = void;
        Node[] rhs = void;

        try
            lhs = parseLHS(text.lhs);
        catch (Exception error)
            assert(0, format!"rule %s: %s.\nleft-hand side\n%s"(text.lhs, text.rhs, error.msg));

        try
            rhs = parseRHS(text.rhs);
        catch (Exception error)
            assert(0, format!"rule %s: %s.\nright-hand side\n%s"(text.lhs, text.rhs, error.msg));

        return new Alternative(lhs, rhs, lhs.position);
    }

    private HyperLhsNode parseLHS(string text)
    {
        auto lexer = TestGrammarLexer(text);
        const token = lexer.front;

        enforce(token.isNonterminal,
            format!"expected a nonterminal\n%s"(token.position));

        lexer.popFront;

        auto nonterminal = buildNonterminal(token.text);
        auto signature = this.signatureByName.get(token.text, null);
        auto params = parseParams(lexer, token, signature);

        enforce(lexer.empty,
            format!"unexpected input\n%s"(lexer.position));

        return new HyperLhsNode(nonterminal, signature, params, token.position);
    }

    private Node[] parseRHS(string text)
    {
        auto lexer = TestGrammarLexer(text);
        Node[] rhs = null;

        while (!lexer.empty)
        {
            const token = lexer.front;

            enforce(token.isTerminal || token.isNonterminal,
                format!"expected a name\n%s"(token.position));

            lexer.popFront;

            auto signature = this.signatureByName.get(token.text, null);
            auto params = parseParams(lexer, token, signature);

            if (token.isTerminal)
            {
                auto terminal = this.hyperGrammarBuilder.buildTerminal(token.text.quote);

                rhs ~= new SymbolNode(terminal, token.position);
            }
            else
            {
                auto nonterminal = buildNonterminal(token.text);

                rhs ~= new HyperSymbolNode(nonterminal, params, token.position);
            }
        }
        return rhs;
    }

    private Params parseParams(ref TestGrammarLexer lexer, Token symbol, Signature signature)
    {
        const position = lexer.position;
        Term[] values = null;

        if (lexer.front.text == "<")
        {
            do
            {
                lexer.popFront;
                values ~= parseTerm(lexer);
            }
            while (lexer.front.text == ",");

            enforce(lexer.front.text == ">",
                format!"expected '>'\n%s"(lexer.position));

            lexer.popFront;
        }

        if (signature is null && values.empty)
            return null;

        enforce(symbol.isNonterminal,
            format!"terminal cannot have parameters: %s\n%s"(symbol.text, symbol.position));
        enforce(signature !is null && signature.length == values.length,
            format!"parameter count differs from signature for %s\n%s"(symbol.text, symbol.position));

        foreach (i, term; values)
            enforce(term.domain is signature.domains[i],
                format!"parameter domain differs from signature for %s\n%s"(symbol.text, symbol.position));

        const key = this.terms.length;

        this.terms ~= values;
        return new Params(key, position);
    }

    private Term parseTerm(ref TestGrammarLexer lexer)
    {
        import std.typecons : No, Yes;

        const position = lexer.position;
        const unequal = (lexer.front.text == "!") ? Yes.unequal : No.unequal;

        if (unequal)
            lexer.popFront;

        const token = lexer.front;

        enforce(token.isNonterminal,
            format!"expected a meta domain\n%s"(token.position));

        lexer.popFront;

        auto domain = this.metaGrammarBuilder.buildNonterminal(token.text);

        if (lexer.front.text == ".")
        {
            enforce(!unequal,
                format!"inequality applies only to variables\n%s"(position));

            lexer.popFront;
            return parseComposite(lexer, domain, token.position);
        }

        Nullable!string number;
        const suffix = lexer.front;

        if (suffix.kind == Token.Kind.number)
        {
            number = suffix.text.nullable;
            lexer.popFront;
        }
        return new Variable(unequal, domain, number, position);
    }

    private Composite parseComposite(ref TestGrammarLexer lexer, Nonterminal domain, Position domainPosition)
    {
        alias ArgumentPositions = Tuple!(Position, "separator", Position, "term");

        const token = lexer.front;

        enforce(token.isTerminal,
            format!"expected a lowercase alternative name\n%s"(token.position));

        lexer.popFront;

        Term[] children = null;
        ArgumentPositions[] argumentPositions = null;
        auto closingPosition = lexer.position;

        if (lexer.front.text == "(")
        {
            do
            {
                const separatorPosition = lexer.position;

                lexer.popFront;
                argumentPositions ~= ArgumentPositions(separatorPosition, lexer.position);
                children ~= parseTerm(lexer);
            }
            while (lexer.front.text == ",");

            enforce(lexer.front.text == ")",
                format!"expected ')'\n%s"(lexer.position));

            closingPosition = lexer.position;
            lexer.popFront;
        }

        Nonterminal[] childDomains = null;

        foreach (child; children)
            childDomains ~= child.domain;

        const name = format!"%s.%s"(domain, token.text);

        if (auto existing = name in this.metaAlternativeByName)
        {
            enforce(existing.childDomains == childDomains,
                format!"conflicting constructor arity or child domains: %s\n%s"(name, token.position));

            return new Composite(existing.alternative, children);
        }

        Node[] rhs = [new SymbolNode(this.metaGrammarBuilder.buildTerminal(name.quote), domainPosition)];
        string separator = "(";

        foreach (i, childDomain; childDomains)
        {
            auto terminal = this.metaGrammarBuilder.buildTerminal(separator.quote);
            const positions = argumentPositions[i];

            rhs ~= new SymbolNode(terminal, positions.separator);
            rhs ~= new SymbolNode(childDomain, positions.term);
            separator = ", ";
        }
        if (!childDomains.empty)
            rhs ~= new SymbolNode(this.metaGrammarBuilder.buildTerminal(")".quote), closingPosition);

        auto alternative = new Alternative(new LhsNode(domain, domainPosition), rhs, domainPosition);

        this.metaGrammarBuilder.add(alternative);
        this.metaAlternativeByName[name] = InferredMetaAlternative(childDomains, alternative);
        return new Composite(alternative, children);
    }
}

/**
 * Preserves the fixture's anonymous name independently of declaration order.
 */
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

private Nonterminal domain(Term term)
{
    if (auto variable = cast(Variable) term)
        return variable.nonterminal;

    auto composite = cast(Composite) term;

    assert(composite !is null);

    return composite.alternative.lhs.nonterminal;
}

@("infers meta alternatives")
unittest
{
    import gamma.grammar.hyper.GrammarDiff : diff;

    auto actual()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("Start<Tree.add(Tree.add(Tree.leaf, Tree.leaf), Tree.leaf)>");
            signature("Start", "<+ Tree>");

            return metaGrammar;
        }
    }

    auto expected()
    {
        with (GrammarBuilder())
        {
            SymbolNode terminal(string spelling)
            {
                return new SymbolNode(buildTerminal(spelling), UndefPos);
            }

            auto tree = buildNonterminal("Tree");
            auto lhs = new LhsNode(tree, UndefPos);
            Node[] rhs = [
                terminal("'Tree.add'"),
                terminal("'('"),
                new SymbolNode(tree, UndefPos),
                terminal("', '"),
                new SymbolNode(tree, UndefPos),
                terminal("')'"),
            ];

            add(new Alternative(lhs, rhs, UndefPos));
            add(new Alternative(lhs, [terminal("'Tree.leaf'")], UndefPos));

            return getGrammar;
        }
    }

    const difference = diff(actual, expected);

    assert(difference.empty, '\n' ~ difference);
}

@("inferred meta alternatives retain affix positions")
unittest
{
    enum text = "Start<Tree.add(Tree.leaf, Tree.leaf)>";

    with (TestHyperGrammarBuilder())
    {
        rule(text);
        signature("Start", "<+ Tree>");

        auto alternatives = metaGrammar.rules.front.alternatives;
        auto leaf = alternatives.front;
        auto add = alternatives.back;

        assert(leaf.position == Position("string", 1, 16, text));
        assert(leaf.lhs.position == leaf.position);
        assert(leaf.rhs.front.position == leaf.position);
        assert(add.position == Position("string", 1, 7, text));
        assert(add.lhs.position == add.position);
        const size_t[] columns = [7, 15, 16, 25, 27, 36];

        assert(add.rhs.length == columns.length);
        foreach (i, column; columns)
            assert(add.rhs[i].position == Position("string", 1, column, text));
    }
}

@("rejects conflicting inferred meta alternatives")
unittest
{
    import core.exception : AssertError;
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("Start", "<+ Tree>");
            rule("Start<Tree.add(Tree.leaf)>");
            rule("Start<Tree.add(Tree.leaf, Tree.leaf)>");

            return hyperGrammar;
        }
    }

    auto error = collectException!AssertError(testGrammar);

    assert(error !is null);
    assert(error.msg.canFind("conflicting"));
    assert(error.msg.canFind("rule Start<Tree.add(Tree.leaf, Tree.leaf)>: .\nleft-hand side"));
}

@("accepts numbered and unequal variables")
unittest
{
    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("Start", "<- Tree, - Tree>");
            rule("Start<Tree1, !Tree1>", "token");

            return hyperGrammar;
        }
    }

    assert(testGrammar !is null);
}

@("rejects a constructor with inconsistent child domains")
unittest
{
    import core.exception : AssertError;
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("Start", "<+ Tree>");
            rule("Start<Tree.node(Tree.leaf)>");
            rule("Start<Tree.node(Other.leaf)>");

            return hyperGrammar;
        }
    }

    auto error = collectException!AssertError(testGrammar);

    assert(error !is null && error.msg.canFind("conflicting"));
}

@("a grammar view retains affixes and duplicate alternatives")
unittest
{
    import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("Start<Tree.leaf>");
            rule("Start<Tree.leaf>");
            signature("Start", "<+ Tree>");

            return hyperGrammar.grammar;
        }
    }

    auto grammar = testGrammar;
    auto alternatives = grammar.ruleOf(grammar.startSymbol).alternatives;

    assert(alternatives.length == 2);
    assert(cast(HyperLhsNode) alternatives[0].lhs !is null);
}

@("signature syntax errors report the nonterminal name and position")
unittest
{
    import core.exception : AssertError;
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            rule("Start", "token");
            signature("Start", "<Tree>");

            return hyperGrammar;
        }
    }

    auto error = collectException!AssertError(testGrammar);

    assert(error !is null);
    assert(error.msg.canFind("signature Start\nexpected '+' or '-'\nstring:1:2"));
}

@("parameter errors report the rule, side, and symbol position")
unittest
{
    import core.exception : AssertError;
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("Branch", "<- Tree>");
            rule("Start", "token Branch");
            rule("Branch<Tree>", "leaf");

            return hyperGrammar;
        }
    }

    auto error = collectException!AssertError(testGrammar);

    assert(error !is null);
    assert(error.msg.canFind(
            "rule Start: token Branch.\nright-hand side\n"
            ~ "parameter count differs from signature for Branch\nstring:1:7"));
}

@("hyper grammar nodes retain signature and affix positions")
unittest
{
    import std.range : front;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("Start", "  <- Tree>");
            rule(" Start<Tree>", "token");

            return hyperGrammar;
        }
    }

    auto grammar = testGrammar;
    auto lhs = cast(HyperLhsNode) grammar.rules.front.alternatives.front.lhs;

    assert(lhs !is null);
    assert(lhs.position == Position("string", 1, 2, " Start<Tree>"));
    assert(lhs.signature.position == Position("string", 1, 3, "  <- Tree>"));
    assert(lhs.params.position == Position("string", 1, 7, " Start<Tree>"));

    auto variable = cast(Variable) grammar.terms(lhs.params.key).front;

    assert(variable !is null);
    assert(variable.position == Position("string", 1, 8, " Start<Tree>"));
}

@("unused signatures add no meta rules")
unittest
{
    with (TestHyperGrammarBuilder())
    {
        rule("Start", "token");
        signature("Unused", "<+ Tree>");

        assert(metaGrammar.rules.empty);
    }
}
