module gamma.grammar.hyper.PrintingHyperVisitor;

import gamma.grammar.affixes.Composite;
import gamma.grammar.affixes.Direction;
import gamma.grammar.affixes.Signature;
import gamma.grammar.affixes.Term;
import gamma.grammar.affixes.Variable;
import gamma.grammar.Alternative;
import gamma.grammar.Grammar;
import gamma.grammar.hyper.Group;
import gamma.grammar.hyper.HyperGrammar;
import gamma.grammar.hyper.HyperLhsNode : HyperLhsNode;
import gamma.grammar.hyper.HyperVisitor;
import gamma.grammar.hyper.Option;
import gamma.grammar.hyper.Params;
import gamma.grammar.hyper.Repetition;
import gamma.grammar.hyper.RepetitionAlternative;
import gamma.grammar.Node;
import gamma.grammar.Rule;
import gamma.grammar.SymbolNode;
import std.range;

public string toPrettyString(Grammar grammar)
{
    import std.array : appender;

    auto writer = appender!string;
    auto visitor = printingHyperVisitor(writer);

    visitor.visit(grammar);
    return writer[];
}

public string toPrettyString(HyperGrammar hyperGrammar)
{
    import std.array : appender;

    auto writer = appender!string;
    auto visitor = printingHyperVisitor(writer, hyperGrammar.terms);

    visitor.visit(hyperGrammar.grammar);
    return writer[];
}

@("pretty printing")
unittest
{
    import diff : diff;
    import gamma.grammar.TestGrammarBuilder : TestGrammarBuilder;
    import std.string : outdent, stripLeft;

    auto testGrammar()
    {
        with (TestGrammarBuilder())
        {
            rule("A", "A");
            rule("A");
            rule("B");
            rule("B", "B");

            return grammar;
        }
    }

    const expected = `
        A:
            A.
        A: .

        B: .
        B:
            B.
        `.outdent.stripLeft;

    const actual = testGrammar.toPrettyString;

    assert(actual == expected, '\n' ~ diff(expected, actual));
}

@("pretty printing preserves terminal delimiters and spaces in affix forms")
unittest
{
    import diff : diff;
    import gamma.grammar.hyper.TestHyperGrammarBuilder : TestHyperGrammarBuilder;
    import std.string : outdent, stripLeft;

    auto testGrammar()
    {
        with (TestHyperGrammarBuilder())
        {
            signature("Start", "<+ Tree>");
            rule("Start<Tree.inc(Tree.zero)>", "a");

            return hyperGrammar;
        }
    }

    const expected = `
        Start <+ 'Tree.inc' '(' 'Tree.zero' ')': Tree>:
            'a'.
        `.outdent.stripLeft;
    const actual = testGrammar.toPrettyString;

    assert(actual == expected, '\n' ~ diff(expected, actual));
}

public auto printingHyperVisitor(Writer)(Writer writer, Term[][] termsByKey = null)
out (visitor; visitor !is null)
{
    return new PrintingHyperVisitor!Writer(writer, termsByKey);
}

private class PrintingHyperVisitor(Writer) : HyperVisitor
{
    private Writer writer;

    private string indentation;

    private Term[][] termsByKey;

    public this(Writer writer, Term[][] termsByKey)
    {
        this.writer = writer;
        this.termsByKey = termsByKey;
    }

    public void visit(Grammar grammar)
    {
        foreach (i, rule; grammar.rules)
        {
            if (i > 0)
                this.writer.put("\n");
            rule.accept(this);
        }
    }

    public void visit(Alternative alternative)
    {
        if (auto lhs = cast(HyperLhsNode) alternative.lhs)
            if (lhs.params !is null)
            {
                printFormalParams(lhs.signature, lhs.params);
                if (!alternative.rhs.empty)
                    this.writer.put(" ");
            }
        foreach (i, node; alternative.rhs)
        {
            if (i > 0)
            {
                this.writer.put("\n");
                this.writer.put(this.indentation);
            }
            node.accept(this);
        }
    }

    public void visit(SymbolNode symbolNode)
    {
        import gamma.grammar.hyper.HyperSymbolNode : HyperSymbolNode;

        this.writer.put(symbolNode.symbol.toString);
        if (auto hyperSymbolNode = cast(HyperSymbolNode) symbolNode)
            if (hyperSymbolNode.params !is null)
            {
                this.writer.put(" ");
                printParams(hyperSymbolNode.params);
            }
    }

    public void visit(Rule rule)
    {
        const name = rule.lhs.nonterminal.toString;

        this.indentation = "    ";
        foreach (alternative; rule.alternatives)
        {
            auto lhs = cast(HyperLhsNode) alternative.lhs;

            this.writer.put(name);
            if (lhs !is null && lhs.params !is null)
            {
                this.writer.put(" ");
                printFormalParams(lhs.signature, lhs.params);
            }
            this.writer.put(":");
            foreach (node; alternative.rhs)
            {
                this.writer.put("\n    ");
                node.accept(this);
            }
            this.writer.put(alternative.rhs.empty ? " .\n" : ".\n");
        }
    }

    public void visit(Group group)
    {
        if (group.params !is null)
        {
            printParams(group.params);
            this.writer.put(" ");
        }
        this.writer.put("(");
        printHyperExpr(group.rule.alternatives);
        this.writer.put("\n");
        this.writer.put(this.indentation);
        this.writer.put(")");
    }

    public void visit(Option option)
    {
        if (option.params !is null)
        {
            printParams(option.params);
            this.writer.put(" ");
        }
        this.writer.put("[");
        printHyperExpr(option.rule.alternatives);
        this.writer.put("\n");
        this.writer.put(this.indentation);
        this.writer.put("]");
        if (option.endParams !is null)
        {
            auto signature = (cast(HyperLhsNode) option.rule.lhs).signature;

            this.writer.put(" ");
            printFormalParams(signature, option.endParams);
        }
    }

    public void visit(Repetition repetition)
    {
        if (repetition.params !is null)
        {
            printParams(repetition.params);
            this.writer.put(" ");
        }
        this.writer.put("{");
        printHyperExpr(repetition.rule.alternatives);
        this.writer.put("\n");
        this.writer.put(this.indentation);
        this.writer.put("}");
        if (repetition.endParams !is null)
        {
            auto signature = (cast(HyperLhsNode) repetition.rule.lhs).signature;

            this.writer.put(" ");
            printFormalParams(signature, repetition.endParams);
        }
    }

    public void visit(RepetitionAlternative alternative)
    {
        visit(cast(Alternative) alternative);
        if (alternative.params !is null)
        {
            this.writer.put(" ");
            printParams(alternative.params);
        }
    }

    private void printParams(Params params)
    in (params !is null)
    {
        const key = params.key;
        auto terms = (key < this.termsByKey.length) ? this.termsByKey[key] : null;

        this.writer.put("<");
        foreach (i, term; terms)
        {
            if (i > 0)
                this.writer.put(", ");
            this.writer.writeAffixForm(term);
        }
        this.writer.put(">");
    }

    private void printFormalParams(Signature signature, Params params)
    in (signature !is null)
    in (params !is null)
    {
        const key = params.key;
        auto terms = (key < this.termsByKey.length) ? this.termsByKey[key] : null;
        auto parameters = lockstep(iota(size_t.max), signature.direction, signature.domains, terms);

        this.writer.put("<");
        foreach (i, direction, domain, term; parameters)
        {
            if (i > 0)
                this.writer.put(", ");
            this.writer.put(direction == Direction.input ? "- " : "+ ");
            this.writer.writeAffixForm(term);
            this.writer.put(": ");
            this.writer.put(domain.toString);
        }
        this.writer.put(">");
    }

    private void printHyperExpr(Alternative[] alternatives)
    {
        const indentation = this.indentation;

        scope (exit)
            this.indentation = indentation;

        this.indentation ~= "    ";
        foreach (i, alternative; alternatives)
        {
            if (i == 0)
            {
                if (alternative.hasContent)
                {
                    this.writer.put("\n");
                    this.writer.put(this.indentation);
                }
            }
            else
            {
                this.writer.put("\n");
                this.writer.put(indentation);
                if (alternative.hasContent)
                    this.writer.put("  | ");
                else
                    this.writer.put("  |");
            }
            alternative.accept(this);
        }
    }
}

private bool hasContent(Alternative alternative)
{
    if (!alternative.rhs.empty)
        return true;
    if (auto lhs = cast(HyperLhsNode) alternative.lhs)
        if (lhs.params !is null)
            return true;
    if (auto repetitionAlternative = cast(RepetitionAlternative) alternative)
        if (repetitionAlternative.params !is null)
            return true;
    return false;
}

/// Writes an affix form with the chosen separator and terminal representation.
package(gamma.grammar) void writeAffixForm(string separator = " ",
    alias renderTerminal = terminal => terminal.toString, Writer)(ref Writer writer, Term term)
{
    import gamma.grammar.Terminal : Terminal;

    if (const variable = cast(Variable) term)
    {
        writer.put(variable.toString);
        return;
    }

    auto composite = cast(Composite) term;

    assert(composite !is null);

    auto terms = composite.terms;

    foreach (i, node; composite.alternative.rhs)
    {
        auto symbol = cast(SymbolNode) node;

        assert(symbol !is null);
        if (i > 0)
            writer.put(separator);
        if (const terminal = cast(Terminal) symbol.symbol)
            writer.put(renderTerminal(terminal));
        else
        {
            writer.writeAffixForm!(separator, renderTerminal)(terms.front);
            terms.popFront;
        }
    }

    assert(terms.empty);
}
