# Analyze ELL(1) on the EBNF grammar

Compute FIRST, FOLLOW and director sets using the original EBNF rules and operators.
Index embedded operators by their anonymous nonterminals and direct named operators
by the enclosing named nonterminal, as in EAGBuilder.

For FOLLOW propagation, initialize a repetition's body continuation with the
union of its FIRST and FOLLOW sets. An option or repetition has a separate exit
director set.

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
Embedded operators inherit the enclosing alternative’s lookahead for redundancy warnings.

Use the original EBNF bodies for recovery and recursive-descent code generation.
The emitter constructs the evaluator-compatible tree with an implicit exit
alternative and recursive repetition records.

Continue using the plain grammar for GrammarProperties, affix validation and LALR generation.
