# Grammar builders for unit tests

Use [TestGrammarBuilder](TestGrammarBuilder.d) for plain grammars and
[TestHyperGrammarBuilder](hyper/TestHyperGrammarBuilder.d) for affix-bearing
hyper grammars. Both collect declarations until `grammar` or `build` is called.
`build` also exposes lexical roots; the hyper builder additionally exposes
`hyperGrammar` and the inferred `metaGrammar`. Its `grammar` view retains the
hyper nodes, so consumers requiring plain nodes need an explicit projection.

```d
auto fixture = TestHyperGrammarBuilder();

with (fixture)
{
    signature("Start", "<+ Tree>");
    lexical("Word");
    rule("Start<Tree.leaf> : Word");
    rule("Word : letter");
}
auto built = fixture.build;
```

Each `rule` is one alternative, without a trailing period or `|`; an empty
right side is allowed. The first rule names the start symbol. Uppercase-initial
names and `_` followed by digits are nonterminals; lowercase-initial names are
terminals. Declare lexical nonterminals once with `lexical`. Duplicate
alternatives are retained. Whitespace is allowed between tokens.

For hyper grammars, declare each parameterized nonterminal once with
`signature`, using `+` for output and `-` for input domains. Omit angle brackets
for zero parameters. Affix variables are domain names with optional numeric
suffixes and `!` for inequality. Composite terms use `Domain.alternative`, with
parenthesized children when present, for example `Tree.add(Tree1, Tree.leaf)`.
Each nested composite names its domain. The builder infers meta alternatives
from these terms and rejects inconsistent child domains or arities.

Invalid declarations raise `GrammarSetupException` to distinguish fixture setup
errors from failures in the code under test. For lowering comparisons, use
[assertEqual](hyper/CanonicalGrammar.d) on the real lowered hyper grammar and
an independently built expected hyper grammar. The comparison prints canonical
rules and affix terms and reports differences without comparing meta grammars.
See [EBNFConverter_test.d](hyper/EBNFConverter_test.d) for complete examples.
