module gamma.grammar.GrammarBuilder;

import gamma.grammar.Alternative;
import gamma.grammar.Grammar;
import gamma.grammar.LhsNode;
import gamma.grammar.Nonterminal;
import gamma.grammar.Rule;
import gamma.grammar.Symbol;
import gamma.grammar.SymbolNode;
import gamma.grammar.Terminal;
import set : Set;
import std.range;

public struct GrammarBuilder
{
    package(gamma.grammar) Nonterminal[string] nonterminalMap;

    package(gamma.grammar) Nonterminal[] nonterminals;

    private Terminal[string] terminalMap;

    private Terminal[] terminals;

    package(gamma.grammar) Alternative[][] alternativesMap;

    private Set!Nonterminal undefinedNonterminals;

    private Set!Nonterminal starredNonterminals;

    public void star(Nonterminal nonterminal)
    {
        this.starredNonterminals.add(nonterminal);
    }

    public Nonterminal buildNonterminal(string representation)
    {
        Nonterminal nonterminal = this.nonterminalMap.get(representation, null);

        if (nonterminal is null)
        {
            const index = this.nonterminals.length;

            nonterminal = new Nonterminal(representation, index);
            this.nonterminalMap[representation] = nonterminal;
            this.nonterminals ~= nonterminal;
            this.alternativesMap ~= null;

            this.undefinedNonterminals.add(nonterminal);
        }
        return nonterminal;
    }

    public Terminal buildTerminal(string representation)
    {
        Terminal terminal = this.terminalMap.get(representation, null);

        if (terminal is null)
        {
            const index = this.terminals.length;

            terminal = new Terminal(representation, index);
            this.terminalMap[representation] = terminal;
            this.terminals ~= terminal;
        }
        return terminal;
    }

    public void add(Alternative alternative)
    {
        Nonterminal lhs = alternative.lhs.nonterminal;
        const index = lhs.index;

        this.undefinedNonterminals.remove(lhs);

        this.alternativesMap[index] ~= alternative;
    }

    /**
     * Returns true if and only if for all nonterminals N on the right hand side
     * exists at least one alternative where the nonterminal N is on the left hand side.
     *
     * @return true if the grammar is well defined; false otherwise
     */
    public bool grammarIsWellDefined()
    {
        return this.undefinedNonterminals.empty;
    }

    @("build well-formed grammar")
    unittest
    {
        import io : UndefPos;

        with (GrammarBuilder())
        {
            auto a = buildNonterminal("A");
            auto b = buildNonterminal("B");

            add(new Alternative(new LhsNode(a, UndefPos), [new SymbolNode(b, UndefPos)], UndefPos));
            add(new Alternative(new LhsNode(b, UndefPos), [], UndefPos));

            assert(grammarIsWellDefined);
        }
    }

    /**
     * Marks all positions for which the grammar is not well defined.
     * If the grammar is well defined no positions are marked.
     */
    public void markErrors()
    {
        import log : error;

        if (this.undefinedNonterminals.empty)
            return;
        foreach (alternatives; alternativesMap)
        {
            foreach (alternative; alternatives)
            {
                foreach (node; alternative.rhs)
                {
                    if (cast(SymbolNode) node) // FIXME: else
                    {
                        Symbol symbol = (cast(SymbolNode) node).symbol;

                        if (cast(Nonterminal) symbol && cast(Nonterminal) symbol in this.undefinedNonterminals)
                            error!"%s is undefined (not on left-hand side of any rule)\n%s"(symbol, node.position);
                    }
                }
            }
        }
    }

    @("mark position as having an error")
    unittest
    {
        import io : UndefPos;

        with (GrammarBuilder())
        {
            Nonterminal A = buildNonterminal("A");
            Nonterminal B = buildNonterminal("B");

            add(new Alternative(new LhsNode(A, UndefPos), [new SymbolNode(B, UndefPos)], UndefPos));

            markErrors;

            // FIXME: how to check this?
        }
    }

    /**
     * Returns the collected grammar rules with the given nonterminal as start symbol.
     * Returns null if the grammar is not well defined.
     *
     * @param startSymbol
     *            the nonterminal which is used as start symbol for the returned grammar
     * @return the collected grammar
     */
    public Grammar getGrammar(Nonterminal startSymbol = null)
    {
        if (!grammarIsWellDefined)
            return null;

        return buildGrammar(startSymbol);
    }

    package(gamma.grammar) Grammar buildGrammar(Nonterminal startSymbol,
        Rule.Lowering[Nonterminal] loweringByNonterminal = null)
    {
        Rule[] rules = null;

        foreach (alternatives; alternativesMap)
            if (!alternatives.empty)
                rules ~= new Rule(alternatives, loweringByNonterminal.get(alternatives.front.lhs.nonterminal, Rule
                        .Lowering()));

        return new Grammar(this.nonterminals, this.terminals, rules, startSymbol, this.starredNonterminals);
    }
}
