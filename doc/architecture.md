# Architecture

Gamma is a hybrid compiler generator mid-migration: new Gamma modules own parsing, validation, and grammar work,
while legacy Epsilon modules still generate and evaluate most compiled compilers.

```text
.eag specification
  │
  ├─ Gamma front end: lex / parse / validate
  │    ├─ meta grammar: describes affix values
  │    └─ hyper grammar: recognizes input and threads affixes
  │
  ├─ Gamma object model + EBNF lowering
  │    └─ simple lexer generation from the plain hyper grammar
  │
  ├─ EAGBuilder compatibility bridge
  │
  ├─ Epsilon evaluator selection
  │    ├─ SLAG: direct one-pass evaluation
  │    ├─ Sweep: parse tree + scheduled evaluation
  │    └─ SOAG: general visit-sequence evaluation
  │
  └─ generated D source + generated compiler
```

The orchestration is [main.d](../src/gamma/main.d#L148).
It analyzes a grammar, converts it to `epsilon.EAG`, selects a backend,
writes generated D plus a standalone `dub.json`, and runs `dub build` unless `--generate` is passed.

## What an EAG is

The input language has two coupled grammars:

- Meta grammar (`=`): defines valid values carried as affixes.
- Hyper grammar (`:`): recognizes subject input and passes those affix values through rules.

For example, `example/abc.eag` uses a meta grammar to build a sequence of `'1'` values while its hyper grammar
recognizes matching runs of `a`, `b`, and `c`.
The start symbol must expose exactly one output affix,
which the analyzer enforces in [analyzer.d](../src/gamma/input/epsilang/analyzer.d#L121).

## Main module areas

| Area | Purpose |
|---|---|
| `src/gamma/input/epsilang/` | Hand-written lexer and recursive-descent parser for `.eag` |
| `src/gamma/grammar/` | Core indexed CFG model and fixed-point analyses |
| `src/gamma/grammar/hyper/` | Affixes, signatures, EBNF nodes, semantic checks |
| `src/gamma/input/earley/` | Parses affix forms against the meta grammar |
| `src/gamma/input/EAGBuilder.d` | Translates Gamma’s model into legacy Epsilon IR |
| `src/gamma/lexgen/` | Simple lexer generation from the plain hyper grammar |
| `src/gamma/lexgen/lalr1/` | Character grammar, lexical conflicts, terminal recognizer, and LR lexer generation |
| `src/gamma/output/` | Shared source-writing utilities such as template inclusion and indentation |
| `src/gamma/parsgen/lalr1/` | LR(1) parser generation using LALR table construction and serialization |
| `src/gamma/parsgen/ell1/` | ELL(1) analysis and recursive-descent emitter |
| `src/epsilon/` | Mature ELL(1) generator and evaluator backends |
| `src/gamma/runtime/` | Shared runtime support for generated parsers and evaluators |
| `fix/` | D source templates spliced into generated compilers |
| `example/`, `test/`, `unittest/` | Grammar corpus and regression coverage |

## Gamma’s front end and model

The Epsilang lexer accepts Unicode identifiers, quoted/raw strings, nested comments, and source-position tracking.
The parser builds both grammars, supports local recovery for multiple diagnostics, and marks `*` definitions as lexical.
Start with [parser.d](../src/gamma/input/epsilang/parser.d#L111).

The plain grammar model is deliberately compact:

- `Grammar`: terminal/nonterminal registries, rules, start symbol, and explicitly starred nonterminals.
- `Rule`: alternatives for one LHS.
- `Alternative`: LHS, RHS nodes, source position.
- `GrammarBuilder`: symbol interning and undefined-reference diagnostics.

See [Grammar.d](../src/gamma/grammar/Grammar.d#L9) and [GrammarBuilder.d](../src/gamma/grammar/GrammarBuilder.d#L16).

`GrammarProperties` computes nullability, productivity, reachability, lexicalness,
and predicate/strong-nullability during construction and exposes them through `const` queries.
It builds reverse RHS occurrence indexes, then uses worklists rather than repeatedly scanning all productions.
[GrammarProperties.d](../src/gamma/grammar/GrammarProperties.d#L20)

## Affixes and hyper grammar

The hyper model adds EAG semantics without complicating the ordinary grammar model:

- `HyperLhsNode` carries a signature and formal parameters.
- `HyperSymbolNode` carries actual parameters.
- `Signature` gives each affix domain and direction (`-` input, `+` output).
- `Variable` captures an affix variable, numeric suffix, and inequality marker.
- `Composite` represents a meta-grammar-derived affix tree.

Parameters are stored indirectly using `Params(key, position)`, indexing side arrays of parsed affix terms.
That allows the parser to collect affix forms first and parse them only after the full meta grammar is known.
[HyperGrammar.d](../src/gamma/grammar/hyper/HyperGrammar.d#L28)

The Earley implementation is only for parsing those affix forms at compiler-generation time;
it is not the generated language parser.
It reconstructs `Variable`/`Composite` trees from Earley item links.
[earley/Parser.d](../src/gamma/input/earley/Parser.d#L54)

`HyperGrammar` validates consistent signatures, required actual parameters, and affix-variable dataflow.
It checks that each variable is defined according to parameter direction and that `!x` has a corresponding `x`.
[HyperGrammar.d](../src/gamma/grammar/hyper/HyperGrammar.d#L157)

## EBNF support

Groups, options, and repetitions remain explicit AST nodes while parsing
so parameter and position information survives.
`EBNFConverter` then lowers them to a plain grammar:

- Group → generated helper rule.
- Option → helper rule plus ε alternative.
- Repetition → right-recursive helper plus ε alternative.
- Direct forms such as `S: ( ... ).` avoid a redundant wrapper helper.

The lowered grammar is cached by `plainHyperGrammar`.
It supplies context-free productions for grammar properties, affix validation,
and LALR generation. The ELL(1) generator uses the original EBNF grammar.
See [EBNFConverter.d](../src/gamma/grammar/hyper/EBNFConverter.d#L22).

## The key migration seam

[EAGBuilder.d](../src/gamma/input/EAGBuilder.d#L32) converts Gamma’s validated object graph
into Epsilon’s compact, index-based IR in four ordered passes:

1. Meta grammar records.
2. Hyper grammar’s linked alternatives/factors and EBNF structures.
3. Signatures, parameters, affix trees, and scoped variable records.
4. Reachability/productivity/nullability bit sets.

This is a semantic conversion, not simple serialization:
affix direction determines whether an occurrence defines or uses a value.
[EAGBuilder.d](../src/gamma/input/EAGBuilder.d#L454)

## Epsilon’s generator backends

`epsilon.EAG` is a compact mutable generator IR,
combining linked grammar structures with integer arenas for parameters, trees, variables, and signatures.
Much of Epsilon still uses a transitional global instance.
[eag.d](../src/epsilon/eag.d#L79)

The default evaluation strategy is:

1. **SLAG** — direct predictive parsing and evaluation when semantic restrictions allow it.
2. **Single sweep** — create a parse tree, topologically schedule semantic work, then evaluate.
3. **SOAG** — general fallback, using partitioned visits for complex dependency graphs.

The integrated Epsilon ELL(1) generator for SLAG computes FIRST/FOLLOW/director sets, rejects incompatible grammars,
creates recovery defaults, and emits parser procedures.
[ell1gen.d](../src/epsilon/ell1gen.d#L349)

[Gamma’s simple lexer generator](../src/gamma/lexgen/CodeGenerator.d)
emits `Lexer` directly from the plain hyper grammar.
EBNF lowering preserves terminal indices.
EAGBuilder uses those indices for its hyper-terminal table and terminal factors
while retaining its own compact nonterminal mapping and EBNF rule construction.
The generated lexer and both ELL(1) parsers add three to the terminal index
because IDs 0–2 are reserved for end of input, unknown token, and separator.

Single-Sweep and SOAG evaluate affixes by traversing the compact syntax tree produced by parsing,
including values derived from lexical nonterminals such as identifiers and numbers.
Strongly nullable predicates other than the start symbol are evaluated without syntax-tree records.

Single-sweep evaluation derives an ordering between RHS factors from variable dependencies.
[sweep.d](../src/epsilon/sweep.d#L272)

SOAG is the most general backend: it derives direct/transitive affix dependencies, selects valid orientations,
creates visit sequences, and optionally performs storage/liveness optimization.
[soag.d](../src/epsilon/soag/soag.d#L440)

## ELL(1) parsing

Gamma generates recursive-descent parsers for Single-Sweep and SOAG, unless `--lalr` is requested.
SLAG uses the Epsilon parser with affix evaluation during parsing.
[ParserModel](../src/gamma/parsgen/ell1/ParserModel.d)
computes FIRST, FOLLOW and director sets over the original hyper EBNF grammar.
It uses the plain grammar for nullability, productivity, reachability and predicates.
Embedded operators have anonymous nonterminals, and direct named operators use the named nonterminal.
The model resolves those rules and passes them and the grammar properties to
[LexicalProperties](../src/gamma/parsgen/ell1/LexicalProperties.d) to classify lexical rules and tails.
The model uses that classification to compute lookahead. The emitter and recovery use the model's
read-only grammar and lexical properties to classify symbols and identify transitions into scanner mode.
FOLLOW propagation includes the repetition's FIRST set in its body continuation.
Options and repetitions have a separate exit director set.
These and the recovery synchronization sets are represented by fixed-size `BitArray`s
indexed by token number. The emitter enumerates set bits in token-number order.
[CodeGenerator](../src/gamma/parsgen/ell1/CodeGenerator.d)
emits procedures with conditional options and iterative repetitions from the original EBNF nodes,
preserving the evaluator's numbered alternatives and recursive tree records.
[Recovery](../src/gamma/parsgen/ell1/Recovery.d) supplies default alternatives and synchronization sets.

The simple lexer provides terminal lookahead, including keywords, symbols and individual characters.
Lexical nonterminals are recognized by the same recursive-descent procedures as syntax rules.
When entering a lexical nonterminal from a syntax rule, the parser switches the lexer
from `Get2` (skipping whitespace and comments) to `Get3` (returning a separator token for them).
On return, the parser consumes any separator and restores `Get2`.
The `-p` option disables this treatment of starred nonterminals.

The parser constructs a compact syntax tree containing rule applications for both syntax and lexical nonterminals.
It passes the tree and syntax-error count to the evaluator.
See [ell1parser.fix.d](../fix/ell1parser.fix.d) and [lexer.fix.d](../fix/lexer.fix.d).

## LR(1) parsing

`--lalr` selects LR(1) parsing and lexing using LALR tables, while retaining Epsilon evaluation:

```text
plain hyper grammar ──> parser projection ──> LALR tables ──> LR(1) runtime
terminals ──> generated prefix trie ────────────────────────┐
lexical nonterminals ──> character grammar ──> LALR tables ─┤
                                                            └─> longest-match lexer
                                                                │
                                                                └─ direct syntax tree ──> Epsilon evaluator
```

The generated `Lexer` module owns the syntax-terminal trie
and runs it beside the character-LR recognizer for lexical nonterminals.
`LR1Lexer` chooses the longer candidate and prefers the terminal on an equal-length tie.
Tokens carry Gamma symbol indices and, for lexical nonterminals, addresses of compact syntax-tree fragments.
The lexer and syntax parser share LALR table construction and serialization.

`gamma.main` passes the output directory and evaluator arity mask to the parser emitter.
Generated modules use fixed names (`Parser`, `Evaluator`, `Lexer`, `LRTables`,
`LexerTables`, `SyntaxTreeWriter`). The executable takes the start symbol name.
Generating another grammar in the same output directory overwrites shared source files.
The generated parser translates Gamma symbol indices to its own token IDs.
Both LR(1) emitters use the plain Gamma hyper grammar.

The parser projection makes lexical hyper nonterminals terminals and removes predicate nodes from syntactic RHSs.
[ParserGrammarBuilder.d](../src/gamma/parsgen/lalr1/ParserGrammarBuilder.d#L31)

`PennelloDeRemer` computes LALR lookaheads on an LR(0) machine using READ/FOLLOW/lookback relations and SCC propagation.
[PennelloDeRemer.d](../src/gamma/parsgen/lalr1/PennelloDeRemer.d#L227)

At runtime, `LR1Lexer` implements longest-match tokenization with whitespace/comment skipping,
while `LR1Parser` constructs the evaluator-compatible syntax tree
and does automatic repair through deletion to anchors and token insertion.
The generated compiler invokes the evaluator only if parsing reports no syntax errors.
[LR1Lexer.d](../src/gamma/runtime/lr/LR1Lexer.d#L69) and
[LR1Parser.d](../src/gamma/runtime/lr/LR1Parser.d#L99)

## Current boundaries to keep in mind

- Epsilang whitespace-rule declarations are intentionally unsupported.
- Earley affix parsing keeps one derivation and does not report ambiguity.
- `Parser.getErrorCount` returns placeholder `42` for any error.
- Some legacy error paths still use `assert` placeholders.
- Template-driven Epsilon generation and its global IR are acknowledged migration debt.

For a focused reading route: [main.d](../src/gamma/main.d#L148) →
[Epsilang parser](../src/gamma/input/epsilang/parser.d#L111) →
[HyperGrammar](../src/gamma/grammar/hyper/HyperGrammar.d#L28) →
[EBNFConverter](../src/gamma/grammar/hyper/EBNFConverter.d#L22) →
[EAGBuilder](../src/gamma/input/EAGBuilder.d#L32) → the relevant Epsilon backend.
