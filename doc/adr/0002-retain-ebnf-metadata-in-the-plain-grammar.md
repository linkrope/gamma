# Retain EBNF metadata alongside the plain grammar

Compute FIRST and FOLLOW sets over the plain grammar to simplify analysis.
Preserve the historical ELL(1) conflict handling for EBNF expressions:

```text
S: ( 'a' | ) ( 'a' | 'b' ).
S: [ 'a' ] ( 'a' | 'b' ).
```

Both definitions partially shadow the empty alternative (generator warning).
Reordering the group to `( | 'a' )` completely shadows the second alternative
(generator error). This dependence on alternative order is questionable.

At lexical token ends, options and repetitions greedily prefer entry over exit,
in general without any conflict diagnostics.

Retain the operator kind alongside the lowered grammar in `gamma.grammar.hyper.LoweredGrammar`,
keyed by the effective left-hand-side nonterminal. Embedded operators have anonymous
nonterminals, while operators forming an entire named rule use that rule's nonterminal.
Embedded operators inherit the enclosing alternative’s lookahead for redundancy warnings.
This metadata also enables conditions for options and loops for repetitions in generated parsers.
