# Coding standards

This is the source of truth for review standards. Read it before changing D code and when reviewing any change.

## D conventions

Use the [D Style](https://dlang.org/dstyle.html) as the baseline and the [D language specification](https://dlang.org/spec/spec.html) for language semantics. These gamma-specific rules take precedence where they are more specific. `dscanner.ini` is the source of truth for mechanically checked style.

Apply these rules to new and substantially changed code in `src/gamma/`, `unittest/`, `test/`, and `fix/`. In `src/epsilon/`, preserve the local legacy style unless the change is already a contained modernization.

### Names and layout

- Use `PascalCase` for types and `camelCase` for functions, methods, and locals. Keep one primary type per matching file.
- Name types and functions by their purpose from the caller's perspective (e.g. `Lexer` for both generated and handwritten lexers).
- Use `camelCase` for private fields. Use `this.` to distinguish a field from a local or parameter; add a trailing underscore only when it distinguishes a field from its accessor.
- Spell domain names in full: `nonterminal`, `alternative`, and `operator`. `lhs`, `rhs`, and `eag` are established exceptions.
- Name primitive values by their domain and unit. In particular, an index must say what it indexes, such as `nonterminalIndex`; introduce a small domain type when the value crosses a module boundary.
- Name mappings for their direction, such as `nonterminalByTerminal`. Prefer a direct relation or a well-named set over a predicate that scans a mapping to rediscover the relation.
- **Newspaper style.** Within a file, place callers above the functions they call and place code that uses a helper type above its definition.
- Prefer a well-named helper to a comment that narrates a block.
- Write Javadoc-style doc comments in the third-person declarative (`Returns ...`). Place `/**` and `*/` on separate lines, with each text line prefixed by ` *`, even for one-sentence comments. Reserve `///` for individual variables.
- Separate groups of declarations from statements with blank lines, both before and after the declarations. This also applies when a declaration follows a complete control-flow statement, including its body.

### D idioms and boundaries

- Use [`Set!Key`](src/set.d) for collections that track only key membership.
- Make query methods `const`; bind locals as `const` after their initial assignment. Use `immutable` when transitive immutability is part of the value's contract.
- At an ownership boundary, copy input arrays with `.dup`. Keep owned mutable arrays private: expose a duplicate or a read-only range, never the backing array.
- Prefer values, slices, or ranges to raw pointers. Reserve pointers for low-level operations and APIs that require them.
- Prefer value parameters and return updated values to the caller. Reserve `ref` parameters for cases that require access to the caller's variable or need to avoid a costly copy.
- Prefer input ranges (`empty`, `front`, `popFront`) for sequential access, including lexer APIs.
- Use UFCS for transformations and range pipelines when it reads left-to-right; use member calls for an object's primary protocol.
- Use `with (object)` when several consecutive operations act on the same object; for example, use `with (fixture)` to set up a test fixture.
- Omit empty parentheses on function and method calls when D permits it.
- Prefer `format!"...%s..."(value)` to concatenating string literals and values with `~`.
- Use standard-library character classification functions instead of comparisons against character ranges.
- Prefer `.front` to `[0]` when accessing the first element of a range. Keep `[0]` when nearby code uses other indices, such as `[1]`, to access the same range or a corresponding range.
- Prefer `.empty` to `.length == 0` or `.length != 0` when checking whether a range has elements.
- Import each name at the narrowest scope that needs it. If only one function uses a name, put the selective import (`import module : name;`) inside that function. If several functions use the name, import it once at module scope.
- Model alternatives with polymorphism, templates, interfaces, or `std.sumtype` before reaching for `cast`. A remaining cast must immediately establish its invariant: bind and validate the outer node before casting its payload.
- Initialize mutable locals explicitly. Represent boolean modes with a `std.typecons.Flag` parameter and `Yes` or `No`, rather than a bare boolean argument.
- Prefer `Type()` for explicit default initialization when it is equivalent to `Type.init`.
- Keep correlated metadata together at module boundaries. When the same group of fields repeatedly crosses a boundary, introduce a focused metadata type.

### Invariants, diagnostics, and tests

- State internal programmer preconditions with `in` contracts; use `assert` for invariants that follow from this module's own logic.
- Report malformed user input through the existing diagnostic path (for positioned input, `Position.markError`) and let the caller decide whether compilation continues.
- Use `enforce(condition, message)` for a boundary check whose only failure action is to throw. Use `enforce!ExceptionType(condition, message)` when the check requires a specific exception type.
- Add a focused `unittest` for each behavior change. Add or update a canonical grammar in `example/` when the behavior is observable in generated-compilation output.
- For grammar-based unit tests, use the [shared grammar builders](unittest/gamma/grammar/TestGrammarBuilder.d).
  Prefer a local fixture function such as `auto testGrammar()` that uses `with (TestHyperGrammarBuilder())`
  to configure a temporary builder and return the grammar.
  Construct grammar objects directly when testing the builder or malformed grammars the fixtures cannot represent. Use real Epsilang as lowering input and a fixture for the expected result; retain generated-compiler end-to-end coverage where generated behavior matters.
- Write multi-line expected text as `` `...`.outdent.strip ``.
- Run focused tests during interactive refinement. Run `dub test --config=example` for accumulated compiler-pipeline changes before committing or on request.
- Update architecture documentation when a change invalidates a documented current boundary or invariant.

## Review conventions

Review against a concrete change request, not just the diff. For an interactive session, treat the user’s requests as the temporary specification and account for every request in a traceability list: request, evidence, and status. Resolve or explicitly surface every open item before handoff.

Review new code for the D conventions above, especially casts, range access, stable local bindings, domain names, mapping direction, and metadata boundaries. Report documented-standard breaches separately from design judgements.

Before handing off D changes, run the style and formatting checks used by [CI](.github/workflows/actions-check.yml). Resolve findings in the changed code or report what remains.

For a change that crosses grammar construction, table generation, generated code, and runtime, review the complete path and its generated-output coverage. Do not accept a passing compile as evidence that the path’s semantics are preserved.
