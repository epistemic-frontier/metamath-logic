# metamath-logic

`metamath-logic` is a small Python package that exports the “logic” layer used by ProofScaffold-based Metamath projects.
It provides reusable propositional and predicate logic artifacts that downstream packages can depend on and link against.

## Versioning

- Package version: `0.0.7`
- ProofScaffold dependency: `proof-scaffold==0.0.10`
- Prelude dependency: `metamath-prelude==0.0.5`

## Installation

This package is published on PyPI: https://pypi.org/project/metamath-logic/

With `uv`:

```bash
uv add metamath-logic
```

## What this package contains

- A ProofScaffold `build.py` entrypoint that emits the logic layer as a linkable unit.
- Authoring-facing propositional and predicate logic libraries (Hilbert-style systems).
- Complete propositional and predicate theorem registries: 2,681 declared
  proofs, all emitted into the verifier-checked build.
- Propositional syntax/helpers beyond the foundation frame: `wa`, `wo`, `wb`,
  `wtru`, `wfal`, `mp`, `idi`, `a1ii`.
- [Predicate sorts and scope](docs/PREDICATE_HILBERT_MODULES.md#predicate-sorts-and-scope).
  In this checkout quantifiers take a `setvar` and a `wff`. Downstream units
  import the typecode from logic and declare their own local variables.
- A migration guide for the logic layer refactor.

## Migration guide

- [`docs/LOGIC_MIGRATION_GUIDE.md`](docs/LOGIC_MIGRATION_GUIDE.md)

## Verification

This repository uses `uv` for reproducible installs and runs `skfd verify --level 1` as the primary correctness gate.

From this repository directory:

```bash
uv sync --locked --dev
uv run --frozen ruff check .
uv run --frozen mypy .
uv run --frozen python -m pytest
uv run --frozen skfd verify --level 1 metamath-logic
```

`skfd verify` builds the package into a verification monolith (under `target/`) and checks it with the configured verifiers.

For a concise verification of the current checkout, run:

```bash
uv run --no-sync skfd verify --level 1 metamath-logic
```

The current monolith contains 2,684 `$p` statements, including all 2,681
registry entries. The driver's 5,341 emitted labels also count declarations
and hypotheses. The local verification gate uses `mmverify`.

### Downstream scope checks

The locked ProofScaffold 0.0.10 verifier can accept a duplicate floating
hypothesis or a reference to a hypothesis in a closed block. After the
locked build, run the following additional check on Python 3.11 or later.

```bash
bash tools/check_mmverify.sh
```

The script uses a temporary `uv` override pinned to
[ProofScaffold #102](https://github.com/epistemic-frontier/proof-scaffold/pull/102).
It reruns the tests and checks the generated database with four downstream
cases. A fresh local binder can use the ambient `wph`. Adding a second active
`$f` for `ph`, omitting the binder type or reusing an expired label must fail.
CI runs this check on Python 3.12. The package dependency and lock stay unchanged.
