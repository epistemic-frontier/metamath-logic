# metamath-logic

`metamath-logic` is a Python library of Hilbert-style proofs for propositional
logic and first-order logic with equality. You can look up a theorem by its
`set.mm` label, inspect its Python proof, or use ProofScaffold to build a
Metamath database for a downstream package.

The [lemma catalogue](LEMMA_CATALOGUE.md) links **1,779 propositional** and
**902 predicate** proofs to their constructors. The builder adds three more
proofs, for **2,684 verified `$p` statements** in the combined database.

## Installation

To add the [published package](https://pypi.org/project/metamath-logic/) to a
project, run `uv add metamath-logic`. The Python import is `logic`.

**Working from source.** The changes to binder types, predicate axioms and
notation described here landed **after** [v0.0.7](https://github.com/epistemic-frontier/metamath-logic/tree/v0.0.7).
The [package metadata](pyproject.toml) still reports `0.0.7`.
To use the updated code, run the following commands from the root of a
[source checkout](https://github.com/epistemic-frontier/metamath-logic).
The lock uses `proof-scaffold==0.0.10` and `metamath-prelude==0.0.5`.

```bash
uv sync --locked --dev --python 3.12
uv run --frozen python
```

## Inspect a proof

The inference `a1i` derives `ψ → φ` from the hypothesis `φ`. Try this in
the Python session above.

```python
from skfd.core.symbols import SymbolInterner
from logic.propositional.hilbert import make
from logic.propositional.hilbert.theorems import SETMM_TO_HILBERT_LEMMAS

system = make(interner=SymbolInterner())
proof = SETMM_TO_HILBERT_LEMMAS["a1i"](system)
symbols = system.interner.symbol_table()
print(proof.name, [step.op for step in proof.steps])
print(" ".join(symbols[t].local_name for t in proof.statement.tokens))
```

```text
a1i ['hyp', 'ref', 'apply']
( ps -> ph )
```

The [proof script](src/logic/propositional/hilbert/implication.py) uses Unicode.
The compiled tokens use ASCII. The parser also accepts ASCII input from clients.

## Verification

Exit the Python session and run these commands from the checkout.

```bash
uv run --frozen ruff check .
uv run --frozen python tools/check_notation.py
uv run --frozen mypy .
uv run --frozen python -m pytest
uv run --frozen skfd verify --level 1 metamath-logic
bash tools/check_mmverify.sh
```

The level 1 command builds `target/metamath-logic_full.mm` and checks it with
`mmverify`. Its companion `target/metamath-logic_full.names.json` records name
mappings. To verify a proof change after setup, rerun the level 1 command.

The final script needs that freshly built database. It temporarily selects a
[scope-aware ProofScaffold revision](https://github.com/epistemic-frontier/proof-scaffold/commit/6804843c100f7609259e856f8e41880820cde61b)
to exercise downstream uses of floating hypotheses. The lock stays unchanged.
[CI](.github/workflows/ci.yml) runs the main checks on Python 3.11–3.14 and
this extra check on 3.12.

## Working with the library

| Task | Start here |
| --- | --- |
| Find a label and follow its dependencies | [Catalogue](LEMMA_CATALOGUE.md) · [Worked example for `pm2.18`](wiki/pm2_18.md) |
| Write a proof or fix a notation diagnostic | [Authoring guide](AUTHORING_STYLE_GUIDE.md) |
| Choose a module or registry | [Module map](docs/MODULE_PLAN.md) · [Propositional logic](docs/PROPOSITIONAL_HILBERT_MODULES.md) |
| Use a quantifier in a downstream package | [Predicate sorts and scope](docs/PREDICATE_HILBERT_MODULES.md#predicate-sorts-and-scope) |
| Update an older consumer or compare with `set.mm` | [Migration guide](docs/LOGIC_MIGRATION_GUIDE.md) |
| Audit the generated database or prepare a release | [Verification and maintenance](docs/ENGINEERING_GUARDRAILS.md) |
