# Contributing

## Building generated compilers from a checkout

Gamma uses DUB to build generated compilers. By default, DUB resolves the published
`gamma:runtime` package. When developing Gamma, use `--runtime DIRECTORY` to pick up local
runtime changes. From the repository root, for example:

```sh
dub run -- --runtime . example/decl-appl.eag
```

Use `--generate` to generate the D sources and `dub.json` without building.

Set the `DC` and `DFLAGS` environment variables to select the D compiler and pass compiler flags
to DUB. For example, on an x86-64 system with LDC:

```sh
DC=ldc2 DFLAGS="-mcpu=x86-64-v2" ./gamma --runtime . example/decl-appl.eag
```

## Testing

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
