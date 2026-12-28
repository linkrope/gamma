# Gamma

Gamma is a compiler generator whose input language combines meta grammars with
hyper grammars.

## Language

**Lexical nonterminal**:
A nonterminal that recognizes one lexical token in source input.

**Starred nonterminal**:
A nonterminal explicitly marked with `*` in a grammar declaration.
_Avoid_: Lexical root

**Useless symbol**:
A symbol that is not reachable from the start symbol
or cannot derive a string of terminals, including the empty string.

**Terminal**:
A literal token written in the grammar and matched directly in source input.
_Avoid_: Quoted terminal

**Hyper grammar**:
The EBNF grammar of an extended affix grammar
that recognizes subject input and can pass affix values between rules.

**ELL(1)**:
Extended LL(1) predictive parsing over EBNF expressions,
with options and repetitions represented explicitly as conditional and iterative parsing constructs.

**Compact syntax tree**:
The evaluator-compatible, contiguous representation of a parsed program's rule applications,
constructed directly by lexing and parsing. It omits terminal occurrences.
_Avoid_: Epsilon syntax tree
