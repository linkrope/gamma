# Contributing

Run the unit tests with:

```sh
dub test
```

To also test generated compilers against the example grammars, run:

```sh
dub test --build=unittest --config=example
```

The example suite builds Gamma and generates test files under `tmp/`, which can be
removed after the run.

Enable the pre-commit hook with:

```sh
git config --local core.hooksPath .githooks
```

The hook runs unit tests and checks style, dependencies, and staged D formatting.

See the [tool/README.md](tool/README.md) for running checks individually.
