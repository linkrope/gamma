module gamma.grammar.PrintingVisitor;

import gamma.grammar.Alternative;
import gamma.grammar.Grammar;
import gamma.grammar.Rule;
import gamma.grammar.SymbolNode;
import gamma.grammar.Visitor;
import std.range;

public string toPrettyString(Grammar grammar)
in (grammar.isPlain)
{
    import std.array : appender;

    auto writer = appender!string;
    auto visitor = printingVisitor(writer);

    visitor.visit(grammar);
    return writer[];
}

public auto printingVisitor(Writer)(Writer writer)
out (visitor; visitor !is null)
{
    return new PrintingVisitor!Writer(writer);
}

private class PrintingVisitor(Writer) : Visitor
{
    private Writer writer;

    public this(Writer writer)
    {
        this.writer = writer;
    }

    public void visit(Grammar grammar)
    in (grammar.isPlain)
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
        foreach (i, node; alternative.rhs)
        {
            if (i > 0)
                this.writer.put(" ");
            node.accept(this);
        }
    }

    public void visit(SymbolNode symbolNode)
    {
        this.writer.put(symbolNode.symbol.toString);
    }

    public void visit(Rule rule)
    {
        this.writer.put(rule.alternatives.front.lhs.nonterminal.toString);
        this.writer.put(" =");
        foreach (i, alternative; rule.alternatives)
        {
            if (i == 0)
            {
                if (!alternative.rhs.empty)
                    this.writer.put("\n    ");
            }
            else
            {
                if (!alternative.rhs.empty)
                    this.writer.put("\n  | ");
                else
                    this.writer.put("\n  |");
            }
            alternative.accept(this);
        }
        if (!rule.alternatives.back.rhs.empty)
            this.writer.put(".\n");
        else
            this.writer.put(" .\n");
    }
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
        A =
            A
          | .

        B =
          | B.
        `.outdent.stripLeft;

    const actual = testGrammar.toPrettyString;

    assert(actual == expected, "\n" ~ diff(expected, actual));
}
