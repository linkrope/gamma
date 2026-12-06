module gamma.grammar.hyper.TestHyperGrammarBuilder;

import gamma.grammar.Alternative : Alternative;
import gamma.grammar.Grammar : Grammar;
import gamma.grammar.GrammarBuilder : GrammarBuilder;
import gamma.grammar.LhsNode : LhsNode;
import gamma.grammar.Node : Node;
import gamma.grammar.Nonterminal : Nonterminal;
import gamma.grammar.SymbolNode : SymbolNode;
import gamma.grammar.TestGrammarBuilder : GrammarSetupException;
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
import std.typecons : Nullable, nullable;

import gamma.grammar.hyper.HyperGrammar : HyperGrammar;

struct BuiltHyperGrammar
{
    Grammar grammar;
    Nonterminal[] lexicalRoots;
    HyperGrammar hyperGrammar;
    Grammar metaGrammar;
}

struct TestHyperGrammarBuilder
{
    private string[] rules;
    private string[] lexicalNames;
    private string[string] signatures;

    void rule(string text)
    {
        this.rules ~= text;
    }

    void lexical(string name)
    {
        this.lexicalNames ~= name;
    }

    void signature(string name, string declaration)
    {
        if (name in this.signatures)
            throw new GrammarSetupException("repeated signature for " ~ name);
        this.signatures[name] = declaration;
    }

    BuiltHyperGrammar build()
    {
        return buildTestHyperGrammar(this.rules, this.lexicalNames, this.signatures);
    }

    Grammar grammar()
    {
        return build.grammar;
    }
}

BuiltHyperGrammar buildTestHyperGrammar(string[] rules, string[] lexicalNames, string[string] declarations)
{
    auto builder = new HyperGrammarBuilder;

    return builder.build(rules, lexicalNames, declarations);
}

private class ParsedTerm
{
    string domain;
    string number;
    bool hasNumber;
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

    BuiltHyperGrammar build(string[] input, string[] lexicalNames, string[string] declarations)
    {
        if (input.length == 0)
            throw new GrammarSetupException("no rules were supplied");
        foreach (name, declaration; declarations)
        {
            auto parser = GrammarNotationParser(declaration, "signature " ~ name);
            Direction[] directions;
            Nonterminal[] domains;

            parser.expect('<');
            do
            {
                Direction direction;

                if (parser.take('+'))
                    direction = Direction.output;
                else if (parser.take('-'))
                    direction = Direction.input;
                else
                    parser.fail("expected '+' or '-'");

                const domain = parser.name;

                if (!isNonterminal(domain))
                    parser.fail("expected a meta domain");
                directions ~= direction;
                domains ~= this.meta.buildNonterminal(domain);
                this.domains[domain] = true;
            }
            while (parser.take(','));
            parser.expect('>');
            parser.finish;
            if (!isNonterminal(name))
                parser.fail("expected a nonterminal name");
            this.signatures[name] = new Signature(directions, domains, Position.init);
        }

        bool[string] definitions;
        string[string] references;

        foreach (index, line; input)
        {
            import std.format : format;

            auto parser = GrammarNotationParser(line, format!"rule %s"(index + 1));
            ParsedRule rule;

            rule.lhs = parseSymbol(parser);
            if (!isNonterminal(rule.lhs.name))
                parser.fail("expected a nonterminal on the left-hand side");
            definitions[rule.lhs.name] = true;
            parser.expect(':');
            while (!parser.done)
            {
                auto symbol = parseSymbol(parser);

                if (isNonterminal(symbol.name))
                    references[symbol.name] = format!"rule %s in '%s'"(index + 1, line);
                rule.rhs ~= symbol;
            }
            this.rules ~= rule;
        }
        foreach (name, context; references)
            if (name !in definitions)
                throw new GrammarSetupException(context ~ ": nonterminal '" ~ name ~ "' has no rule");
        foreach (name; declarations.byKey)
            if (name !in definitions)
                throw new GrammarSetupException("signature for undefined nonterminal '" ~ name ~ "'");
        foreach (ref alternative; this.alternatives)
        {
            Node[] rhs;
            auto lhs = this.meta.buildNonterminal(alternative.domain);

            rhs ~= new SymbolNode(this.meta.buildTerminal(alternative.name), Position.init);
            foreach (child; alternative.children)
                rhs ~= new SymbolNode(this.meta.buildNonterminal(child), Position.init);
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
        foreach (rule; this.rules)
        {
            auto lhs = this.hyper.buildNonterminal(rule.lhs.name);
            auto signature = this.signatures.get(rule.lhs.name, null);
            auto params = buildParams(rule.lhs, signature);
            auto lhsNode = new HyperLhsNode(lhs, signature, params, Position.init);
            Node[] rhs;

            foreach (symbol; rule.rhs)
            {
                if (isNonterminal(symbol.name))
                {
                    auto nonterminal = this.hyper.buildNonterminal(symbol.name);

                    rhs ~= new HyperSymbolNode(nonterminal,
                        buildParams(symbol, this.signatures.get(symbol.name, null)), Position.init);
                }
                else
                {
                    if (symbol.terms.length)
                        throw new GrammarSetupException(symbol.context ~ ": terminal cannot have parameters: " ~ symbol
                                .name);
                    rhs ~= new SymbolNode(this.hyper.buildTerminal(symbol.name), Position.init);
                }
            }
            this.hyper.add(new Alternative(lhsNode, rhs, Position.init));
        }

        auto start = this.hyper.buildNonterminal(this.rules[0].lhs.name);
        auto grammar = this.hyper.getGrammar(start);

        if (grammar is null)
            throw new GrammarSetupException("undefined hyper nonterminal");

        auto hyperGrammar = buildHyperGrammar(grammar, this.terms);

        if (hyperGrammar is null)
            throw new GrammarSetupException("invalid hyper grammar or affix flow");

        Nonterminal[] lexicalRoots;
        bool[string] seen;

        foreach (name; lexicalNames)
        {
            if (name in seen)
                throw new GrammarSetupException("repeated lexical declaration: " ~ name);

            Nonterminal root;

            foreach (nonterminal; grammar.nonterminals)
                if (nonterminal.toString == name)
                    root = nonterminal;
            if (root is null)
                throw new GrammarSetupException("undefined lexical nonterminal: " ~ name);
            seen[name] = true;
            lexicalRoots ~= root;
        }

        auto metaGrammar = this.meta.getGrammar;

        if (metaGrammar is null)
            throw new GrammarSetupException("undefined meta domain");
        return BuiltHyperGrammar(grammar, lexicalRoots, hyperGrammar, metaGrammar);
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
        if (signature is null && symbol.terms.length == 0)
            return null;
        if (signature is null || signature.length != symbol.terms.length)
            throw new GrammarSetupException(symbol.context ~ ": parameter count differs from signature for " ~ symbol
                    .name);

        Term[] values;

        foreach (index, term; symbol.terms)
        {
            if (term.domain != signature.domains[index].toString)
                throw new GrammarSetupException(symbol.context ~ ": parameter domain differs from signature for " ~ symbol
                        .name);
            values ~= materialize(term);
        }

        const key = this.terms.length;

        this.terms ~= values;
        return new Params(key, Position.init);
    }

    Term materialize(ParsedTerm term)
    {
        if (!term.composite)
        {
            Nullable!string number;

            if (term.hasNumber)
                number = term.number.nullable;
            return new Variable(term.unequal, this.meta.buildNonterminal(term.domain), number, Position.init);
        }

        Term[] children;

        foreach (child; term.children)
            children ~= materialize(child);
        return new Composite(this.alternatives[term.alternativeIndex].alternative, children);
    }

    ParsedSymbol parseSymbol(ref GrammarNotationParser parser)
    {
        import std.format : format;

        ParsedSymbol symbol;

        parser.skip;
        symbol.context = format!"%s, column %s in '%s'"(parser.context, parser.offset + 1, parser.text);
        symbol.name = parser.name;
        if (parser.take('<'))
        {
            do
                symbol.terms ~= parseTerm(parser);
            while (parser.take(','));
            parser.expect('>');
        }
        return symbol;
    }

    ParsedTerm parseTerm(ref GrammarNotationParser parser)
    {
        import std.ascii : isDigit;

        auto term = new ParsedTerm;

        term.unequal = parser.take('!');

        auto domain = parser.name;

        if (!isNonterminal(domain))
            parser.fail("expected a meta domain");
        if (parser.take('.'))
        {
            if (term.unequal)
                parser.fail("inequality applies only to variables");
            term.domain = domain;
            term.composite = true;
            this.domains[domain] = true;

            const name = parser.name;

            if (isNonterminal(name))
                parser.fail("expected a lowercase alternative name");

            const key = domain ~ "." ~ name;

            if (auto existing = key in this.alternativeIndexes)
                term.alternativeIndex = *existing;
            else
            {
                term.alternativeIndex = this.alternatives.length;
                this.alternativeIndexes[key] = term.alternativeIndex;
                this.alternatives ~= MetaAlternative(domain, name);
            }
            if (parser.take('('))
            {
                do
                    term.children ~= parseTerm(parser);
                while (parser.take(','));
                parser.expect(')');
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
        else
        {
            size_t end = domain.length;

            while (end && domain[end - 1].isDigit)
                --end;
            term.domain = domain[0 .. end];
            this.domains[term.domain] = true;
            if (end != domain.length)
            {
                term.hasNumber = true;
                term.number = domain[end .. $];
            }
        }
        return term;
    }

    bool[string] seenAlternatives;
    bool[string] domains;
}

private bool isNonterminal(string name)
{
    return name.length && ((name[0] >= 'A' && name[0] <= 'Z') || name[0] == '_');
}

private struct GrammarNotationParser
{
    string text;
    string context;
    size_t offset;

    void skip()
    {
        import std.ascii : isWhite;

        while (this.offset < this.text.length && this.text[this.offset].isWhite)
            ++this.offset;
    }

    bool done()
    {
        skip;
        return this.offset == this.text.length;
    }

    bool take(char token)
    {
        skip;
        if (this.offset < this.text.length && this.text[this.offset] == token)
        {
            ++this.offset;
            return true;
        }
        return false;
    }

    void expect(char token)
    {
        import std.format : format;

        if (!take(token))
            fail(format!"expected '%s'"(token));
    }

    string name()
    {
        import std.ascii : isAlpha, isAlphaNum, isDigit;

        skip;

        const start = this.offset;

        if (this.offset < this.text.length && this.text[this.offset] == '_')
        {
            ++this.offset;
            while (this.offset < this.text.length && this.text[this.offset].isDigit)
                ++this.offset;
            if (this.offset == start + 1)
                fail("expected digits after '_'");
        }
        else
        {
            if (this.offset == this.text.length || !this.text[this.offset].isAlpha)
                fail("expected a name");
            ++this.offset;
            while (this.offset < this.text.length && this.text[this.offset].isAlphaNum)
                ++this.offset;
        }
        return this.text[start .. this.offset];
    }

    void finish()
    {
        if (!done)
            fail("unexpected input");
    }

    void fail(string reason)
    {
        import std.format : format;

        throw new GrammarSetupException(format!"%s, column %s in '%s': %s"(
                this.context, this.offset + 1, this.text, reason));
    }
}

@("constructs hyper grammar and inferred meta alternatives")
unittest
{
    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        rule("Start<Tree.add(Tree.leaf, Tree.leaf)>:");
        signature("Start", "<+ Tree>");
    }

    auto built = builder.build;

    assert(built.hyperGrammar !is null);
    assert(built.metaGrammar.rules.length == 1);
    assert(built.metaGrammar.rules[0].alternatives.length == 2);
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
        rule("Start<Tree.add(Tree.leaf)>:");
        rule("Start<Tree.add(Tree.leaf, Tree.leaf)>:");
    }

    auto error = collectException!GrammarSetupException(builder.build);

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
        rule("Start<Tree1, !Tree1>: token");
    }

    assert(builder.build.hyperGrammar !is null);
}

@("plain grammars provide both grammar views")
unittest
{
    auto builder = TestHyperGrammarBuilder();

    builder.rule("Start: token");

    auto built = builder.build;

    assert(built.hyperGrammar !is null);
    assert(built.hyperGrammar.grammar is built.grammar);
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
        rule("Start<Tree.node(Tree.leaf)>:");
        rule("Start<Tree.node(Other.leaf)>:");
    }

    auto error = collectException!GrammarSetupException(builder.build);

    assert(error !is null && error.msg.canFind("conflicting"));
}

@("a grammar view retains affixes and duplicate alternatives")
unittest
{
    import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;

    auto builder = TestHyperGrammarBuilder();

    with (builder)
    {
        rule("Start<Tree.leaf>:");
        rule("Start<Tree.leaf>:");
        signature("Start", "<+ Tree>");
    }

    auto grammar = builder.grammar;
    auto alternatives = grammar.ruleOf(grammar.startSymbol).alternatives;

    assert(alternatives.length == 2);
    assert(cast(HyperLhsNode) alternatives[0].lhs !is null);
}
