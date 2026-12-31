# Agent navigation

- **D code, regression coverage, or review:** Read [coding standards](CODING_STANDARDS.md) before creating or substantially changing `.d` code, or reviewing a change.
- **Pipeline, generated compilers, module ownership, or source navigation:** Read [architecture](doc/architecture.md).
- **Target dependencies:** Ask the user before changing [tool/dependencies.puml](tool/dependencies.puml).
- **Suspected bugs:** Explicitly notify the user before introducing or retaining a workaround or special-case expectation in code or tests. State the expected behavior, observed behavior, and why the special case is needed.

## Agent skills

### Issue tracker

Issues and specs are tracked in GitHub Issues. See `doc/agents/issue-tracker.md`.

### Triage labels

This repository has no configured triage-label vocabulary. See `doc/agents/triage-labels.md`.

### Domain docs

This is a single-context repository. See `doc/agents/domain.md`.
