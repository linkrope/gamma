module gamma.grammar.hyper.TestHyperGrammarBuilder;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarBuilder : GrammarBuilder;
import gamma.grammar.LhsNode : LhsNode;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.TestGrammarBuilder : GrammarBuilderException, GrammarNotationParser, markStarredNonterminals,
    isNonterminalName, RuleText, terminalRepresentation, Token;
import gamma.grammar.affixes.Composite : Composite;
import gamma.grammar.affixes.Direction : Direction;
import gamma.grammar.affixes.Signature : Signature;
import gamma.grammar.affixes.Term : Term;
import gamma.grammar.affixes.Variable : Variable;
import gamma.grammar.hyper.HyperGrammar : buildHyperGrammar;
import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;
import gamma.grammar.hyper.HyperSymbolNode : HyperSymbolNode;
import gamma.grammar.hyper.Params : Params;
import gamma.util.Position : Position;
import std.exception : enforce;
import std.format : format;
import std.range : empty;
import std.typecons : Nullable, nullable;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;

struct TestHyperGrammarBuilder
{
    private RuleText[] rules;
    private string[] lexicalNames;
    private string[] nonterminalNames;
    private string[string] signatures;

    void rule(string lhs, string rhs = null)
    {
        this.rules ~= RuleText(lhs, rhs);
    }

    void lexical(string name)
    {
        this.lexicalNames ~= name;
    }

    void nonterminal(string name)
    {
        enforce!GrammarBuilderException(name.isNonterminalName, format!"invalid nonterminal declaration '%s'"(name));
        this.nonterminalNames ~= name;
    }

    void signature(string name, string declaration)
    {
        enforce!GrammarBuilderException(name !in this.signatures, format!"repeated signature for %s"(name));
        this.signatures[name] = declaration;
    }

    HyperGrammar hyperGrammar()
    {
        return build.hyperGrammar;
    }

    Grammar metaGrammar()
    {
        return build.metaGrammar;
    }

    /// The underlying hyper rule grammar, including affix nodes.
    Grammar grammar()
    {
        return hyperGrammar.grammar;
    }

    private auto build()
    {
        return (new HyperGrammarBuilder).build(
            this.rules, this.lexicalNames, this.signatures, this.nonterminalNames);
    }
}

private class ParsedTerm
{
    string domain;
    Nullable!string number;
    bool unequal;
    bool composite;
    size_t alternativeIndex;
    ParsedTerm[] children;
}

private struct MetaAlternative
{
    string domain;
    string name;
    string[] children;
    Alternative alternative;
}

private struct ParsedSymbol
{
    string name;
    bool isNonterminal;
    ParsedTerm[] terms;
    string context;
}

private struct ParsedRule
{
    ParsedSymbol lhs;
    ParsedSymbol[] rhs;
}

private class HyperGrammarBuilder
{
    GrammarBuilder hyper;
    GrammarBuilder meta;
    Signature[string] signatures;
    MetaAlternative[] alternatives;
    size_t[string] alternativeIndexes;
    ParsedRule[] rules;
    Term[][] terms;

    auto build(RuleText[] input, string[] lexicalNames, string[string] declarations,
        string[] nonterminalNames)
    {
        import std.typecons : tuple;

        enforce!GrammarBuilderException(!input.empty, "no rules were supplied");
        readSignatures(declarations);
        parseRules(input, declarations);
        buildMetaRules;
        buildHyperRules;
        foreach (name; nonterminalNames)
            this.hyper.buildNonterminal(name);

        this.hyper.markStarredNonterminals(lexicalNames);

        auto start = this.hyper.buildNonterminal(this.rules[0].lhs.name);
        auto grammar = this.hyper.buildGrammar(start);
        auto hyperGrammar = buildHyperGrammar(grammar, this.terms);

        enforce!GrammarBuilderException(hyperGrammar !is null, "invalid hyper grammar or affix flow");

        auto metaGrammar = this.meta.getGrammar;

        enforce!GrammarBuilderException(metaGrammar !is null, "undefined meta domain");
        return tuple!("metaGrammar", "hyperGrammar")(metaGrammar, hyperGrammar);
    }

    private void readSignatures(string[string] declarations)
    {
        foreach (name, declaration; declarations)
            this.signatures[name] = parseSignature(name, declaration);
    }

    private Signature parseSignature(string name, string declaration)
    {
        auto parser = GrammarNotationParser(declaration, "signature " ~ name);
        Direction[] directions;
        Nonterminal[] domains;

        parser.expect("<");
        parser.lexer.popFront;
        for (;;)
        {
            Direction direction;

            if (parser.lexer.front.text == "+")
                direction = Direction.output;
            else if (parser.lexer.front.text == "-")
                direction = Direction.input;
            else
                parser.fail("expected '+' or '-'");

            parser.lexer.popFront;

            const domain = parser.expectName;

            if (!domain.isNonterminal)
                parser.fail("expected a meta domain");
            parser.lexer.popFront;
            directions ~= direction;
            domains ~= this.meta.buildNonterminal(domain.text);
            this.domains[domain.text] = true;
            if (parser.lexer.front.text != ",")
                break;
            parser.lexer.popFront;
        }
        parser.expect(">");
        parser.lexer.popFront;
        parser.finish;
        if (!name.isNonterminalName)
            parser.fail("expected a nonterminal name");
        return new Signature(directions, domains, Position.init);
    }

    private void parseRules(RuleText[] input, string[string] declarations)
    {
        bool[string] definitions;

        foreach (index, text; input)
        {
            auto parser = GrammarNotationParser(text.lhs, format!"rule %s left-hand side"(index + 1));
            ParsedRule rule;

            rule.lhs = parseSymbol(parser);
            if (!rule.lhs.isNonterminal)
                parser.fail("expected a nonterminal on the left-hand side");
            definitions[rule.lhs.name] = true;
            parser.finish;
            parser = GrammarNotationParser(text.rhs, format!"rule %s right-hand side"(index + 1));

            while (!parser.lexer.empty)
            {
                auto symbol = parseSymbol(parser);

                rule.rhs ~= symbol;
            }
            this.rules ~= rule;
        }
        foreach (name; declarations.byKey)
            enforce!GrammarBuilderException(name in definitions,
                format!"signature for undefined nonterminal '%s'"(name));
    }

    private void buildMetaRules()
    {
        import std.format : format;

        foreach (ref alternative; this.alternatives)
        {
            Node[] rhs;
            auto lhs = this.meta.buildNonterminal(alternative.domain);

            const prefix = format!"%s.%s"(alternative.domain, alternative.name);

            rhs ~= new SymbolNode(this.meta.buildTerminal(prefix.terminalRepresentation), Position.init);

            string separator = "(";

            foreach (child; alternative.children)
            {
                rhs ~= new SymbolNode(this.meta.buildTerminal(separator.terminalRepresentation), Position.init);
                rhs ~= new SymbolNode(this.meta.buildNonterminal(child), Position.init);
                separator = ", ";
            }
            if (alternative.children.length)
                rhs ~= new SymbolNode(this.meta.buildTerminal(")".terminalRepresentation), Position.init);
            alternative.alternative = new Alternative(new LhsNode(lhs, Position.init), rhs, Position.init);
            this.meta.add(alternative.alternative);
        }
        // Domains used only by variables still need a navigable meta rule.
        foreach (name; this.domains.byKey)
            if (!hasAlternative(name))
            {
                auto domain = this.meta.buildNonterminal(name);

                this.meta.add(new Alternative(new LhsNode(domain, Position.init), [], Position.init));
            }
    }

    private void buildHyperRules()
    {
        foreach (rule; this.rules)
        {
            auto lhs = this.hyper.buildNonterminal(rule.lhs.name);
            auto signature = this.signatures.get(rule.lhs.name, null);
            auto params = buildParams(rule.lhs, signature);
            auto lhsNode = new HyperLhsNode(lhs, signature, params, Position.init);
            Node[] rhs;

            foreach (symbol; rule.rhs)
            {
                if (symbol.isNonterminal)
                {
                    auto nonterminal = this.hyper.buildNonterminal(symbol.name);

                    rhs ~= new HyperSymbolNode(nonterminal,
                        buildParams(symbol, this.signatures.get(symbol.name, null)), Position.init);
                }
                else
                {
                    enforce!GrammarBuilderException(symbol.terms.empty,
                        format!"terminal cannot have parameters: %s\n%s"(symbol.name, symbol.context));
                    rhs ~= new SymbolNode(this.hyper.buildTerminal(symbol.name.terminalRepresentation), Position.init);
                }
            }
            this.hyper.add(new Alternative(lhsNode, rhs, Position.init));
        }
    }

    bool hasAlternative(string domain)
    {
        foreach (alternative; this.alternatives)
            if (alternative.domain == domain)
                return true;
        return false;
    }

    Params buildParams(ParsedSymbol symbol, Signature signature)
    {
        if (signature is null && symbol.terms.empty)
            return null;
        enforce!GrammarBuilderException(signature !is null && signature.length == symbol.terms.length,
            format!"parameter count differs from signature for %s\n%s"(symbol.name, symbol.context));

        Term[] values;

        foreach (index, term; symbol.terms)
        {
            enforce!GrammarBuilderException(term.domain == signature.domains[index].toString,
                format!"parameter domain differs from signature for %s\n%s"(symbol.name, symbol.context));
            values ~= materialize(term);
        }

        const key = this.terms.length;

        this.terms ~= values;
        return new Params(key, Position.init);
    }

    Term materialize(ParsedTerm term)
    {
        if (!term.composite)
            return new Variable(term.unequal, this.meta.buildNonterminal(term.domain), term.number, Position.init);

        Term[] children;

        foreach (child; term.children)
            children ~= materialize(child);
        return new Composite(this.alternatives[term.alternativeIndex].alternative, children);
    }

    ParsedSymbol parseSymbol(ref GrammarNotationParser parser)
    {
        ParsedSymbol symbol;
        const token = parser.expectName;

        symbol.context = parser.diagnosticContext;
        parser.lexer.popFront;
        symbol.name = token.text;
        symbol.isNonterminal = token.isNonterminal;
        if (parser.lexer.front.text == "<")
        {
            parser.lexer.popFront;
            for (;;)
            {
                symbol.terms ~= parseTerm(parser);
                if (parser.lexer.front.text != ",")
                    break;
                parser.lexer.popFront;
            }
            parser.expect(">");
            parser.lexer.popFront;
        }
        return symbol;
    }

    ParsedTerm parseTerm(ref GrammarNotationParser parser)
    {
        auto term = new ParsedTerm;

        term.unequal = parser.lexer.front.text == "!";
        if (term.unequal)
            parser.lexer.popFront;

        const domain = parser.expectName;

        if (!domain.isNonterminal)
            parser.fail("expected a meta domain");
        parser.lexer.popFront;
        if (parser.lexer.front.text == ".")
        {
            parser.lexer.popFront;
            parseComposite(parser, term, domain.text);
        }
        else
        {
            const suffix = parser.lexer.front;

            term.domain = domain.text;
            if (suffix.kind == Token.Kind.number)
            {
                term.number = suffix.text.nullable;
                parser.lexer.popFront;
            }
            this.domains[term.domain] = true;
        }
        return term;
    }

    private void parseComposite(ref GrammarNotationParser parser, ParsedTerm term, string domain)
    {
        if (term.unequal)
            parser.fail("inequality applies only to variables");
        term.domain = domain;
        term.composite = true;
        this.domains[domain] = true;

        const alternativeToken = parser.expectName;

        if (!alternativeToken.isTerminal)
            parser.fail("expected a lowercase alternative name");

        parser.lexer.popFront;

        const name = alternativeToken.text;
        const key = domain ~ "." ~ name;

        if (auto existing = key in this.alternativeIndexes)
            term.alternativeIndex = *existing;
        else
        {
            term.alternativeIndex = this.alternatives.length;
            this.alternativeIndexes[key] = term.alternativeIndex;
            this.alternatives ~= MetaAlternative(domain, name);
        }
        if (parser.lexer.front.text == "(")
        {
            parser.lexer.popFront;
            for (;;)
            {
                term.children ~= parseTerm(parser);
                if (parser.lexer.front.text != ",")
                    break;
                parser.lexer.popFront;
            }
            parser.expect(")");
            parser.lexer.popFront;
        }

        string[] children;

        foreach (child; term.children)
            children ~= child.domain;

        auto alternative = &this.alternatives[term.alternativeIndex];

        // A sentinel distinguishes the first nullary occurrence from an unseen one.
        if (key in this.seenAlternatives && alternative.children != children)
            parser.fail("conflicting constructor arity or child domains: " ~ key);
        alternative.children = children;
        this.seenAlternatives[key] = true;
    }

    bool[string] seenAlternatives;
    bool[string] domains;
}

@("constructs hyper grammar and inferred meta alternatives")
unittest
{
    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        rule("Start<Tree.add(Tree.leaf, Tree.leaf)>");
        signature("Start", "<+ Tree>");
    }

    auto metaGrammar = builder.metaGrammar;

    assert(builder.hyperGrammar !is null);
    assert(metaGrammar.rules.length == 1);
    assert(metaGrammar.rules[0].alternatives.length == 2);
}

@("rejects conflicting inferred meta alternatives")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        signature("Start", "<+ Tree>");
        rule("Start<Tree.add(Tree.leaf)>");
        rule("Start<Tree.add(Tree.leaf, Tree.leaf)>");
    }

    auto error = collectException!GrammarBuilderException(builder.hyperGrammar);

    assert(error !is null);
    assert(error.msg.canFind("conflicting"));
    assert(error.msg.canFind("rule 2"));
}

@("accepts numbered and unequal variables")
unittest
{
    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        signature("Start", "<- Tree, - Tree>");
        rule("Start<Tree1, !Tree 1>", "token");
    }

    assert(builder.hyperGrammar !is null);
}

@("plain grammars provide both grammar views")
unittest
{
    auto builder = TestHyperGrammarBuilder();

    builder.rule("Start", "token");

    assert(builder.hyperGrammar.grammar.isPlain);
    assert(builder.grammar.isPlain);
}

@("rejects a constructor with inconsistent child domains")
unittest
{
    import std.algorithm : canFind;
    import std.exception : collectException;

    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        signature("Start", "<+ Tree>");
        rule("Start<Tree.node(Tree.leaf)>");
        rule("Start<Tree.node(Other.leaf)>");
    }

    auto error = collectException!GrammarBuilderException(builder.hyperGrammar);

    assert(error !is null && error.msg.canFind("conflicting"));
}

@("a grammar view retains affixes and duplicate alternatives")
unittest
{
    import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;

    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        rule("Start<Tree.leaf>");
        rule("Start<Tree.leaf>");
        signature("Start", "<+ Tree>");
    }

    auto grammar = builder.grammar;
    auto alternatives = grammar.ruleOf(grammar.startSymbol).alternatives;

    assert(alternatives.length == 2);
    assert(cast(HyperLhsNode) alternatives[0].lhs !is null);
}

static foreach (name; ["_", "_A", "_1a", "word", "Start!"])
{
    @("invalid lexical name: " ~ name)
    unittest
    {
        import std.algorithm : canFind;
        import std.exception : collectException;

        with (TestHyperGrammarBuilder())
        {
            rule("Start", "token");
            lexical(name);

            auto error = collectException!GrammarBuilderException(hyperGrammar);

            assert(error !is null && error.msg.canFind("invalid or repeated lexical declaration"));
        }
    }
}

static foreach (name; ["_", "_A", "_1a", "Start!"])
{
    @("invalid signature name: " ~ name)
    unittest
    {
        import std.algorithm : canFind;
        import std.exception : collectException;

        with (TestHyperGrammarBuilder())
        {
            rule("Start", "token");
            signature(name, "<+ Tree>");

            auto error = collectException!GrammarBuilderException(hyperGrammar);

            assert(error !is null && error.msg.canFind("expected a nonterminal name"));
        }
    }
}
