# Verifying and maintaining metamath-logic

[Build commands](../README.md#verification) · [Authoring guide](../AUTHORING_STYLE_GUIDE.md) · [Module map](MODULE_PLAN.md)

## Pick the check that matches the change

Start with `uv sync --locked --dev --python 3.12` at the repository root.
Run the [full CI sequence](../README.md#verification) before submitting a
proof or builder change. Use the focused checks below while iterating.

| Change | Focused check | What it catches |
| --- | --- | --- |
| Formula spelling | `uv run --frozen python tools/check_notation.py` and [test_notation.py](../tests/test_notation.py) | Noncanonical literals, accidental edits outside formulas and changes to compiled tokens |
| Registration | [test_proof_surface.py](../tests/test_proof_surface.py) and the [database audit](#audit-the-proof-labels) | Registry overlap, unresolved references and missing proofs |
| Binder, axiom or syntax | [test_predicate_sorts.py](../tests/test_predicate_sorts.py) | Invalid sorts, changes in mandatory hypothesis order, formula drift and missing `$d` pairs |
| Downstream use of `$f` | [check_mmverify.sh](../tools/check_mmverify.sh) after a fresh level 1 build | Duplicate or expired hypotheses and missing binder types |
| Documentation and catalogue | Run the examples, follow source links and [check the generator](#refresh-the-catalogue) | Broken examples, incorrect anchors and stale rows |

For example, run the two most relevant tests after changing a predicate
formula, then rebuild the database.

```bash
uv run --frozen python -m pytest tests/test_predicate_sorts.py tests/test_notation.py
uv run --frozen skfd verify --level 1 metamath-logic
bash tools/check_mmverify.sh
```

## Audit the proof labels

The driver's coverage line compares declared labels with emitted labels.
A matching `$a` can satisfy a label lookup even when a theorem should have a
proof. After the locked build, run this from the repository root to compare
the actual `$p` statements with both registries.

```bash
uv run --frozen python - <<'PY'
from pathlib import Path
from skfd.verifier import mmverify
from logic.predicate.hilbert.theorems import SETMM_TO_PREDICATE_THEOREMS
from logic.propositional.hilbert.theorems import SETMM_TO_HILBERT_LEMMAS

mmverify.verbosity = 0
db = mmverify.MM()
with Path("target/metamath-logic_full.mm").open(encoding="ascii") as stream:
    db.read(mmverify.toks(stream))

registered = SETMM_TO_HILBERT_LEMMAS.keys() | SETMM_TO_PREDICATE_THEOREMS.keys()
proved = {label for label, (kind, _) in db.labels.items() if kind == "$p"}
assert not registered - proved, sorted(registered - proved)
assert proved - registered == {"idi", "a1ii", "weq"}, sorted(proved - registered)
print(len(registered), "registered,", len(proved), "proved")
PY
```

The current result is `2681 registered, 2684 proved`. The
[module map](MODULE_PLAN.md#reading-the-counts) explains the counts.
For changes to notation or internal representation, save both
`target/metamath-logic_full.mm` and `target/metamath-logic_full.names.json`
from the base revision and compare them byte for byte after rebuilding.
When a frame intentionally changes, check each affected consumer.

## Why the scope check is separate

ProofScaffold 0.1.0 checks active hypotheses in ordinary and compressed
proofs. [The replay script](../tools/check_mmverify.sh) uses the same
dependency lock as the main build. It reruns the ordinary tests and
[four consumer cases](../tests/check_mmverify.py). One uses a new binder
and the ambient `wph`. The others must fail for a duplicate `$f`, a missing
binder type and a reference to an inactive hypothesis.

Run the replay with Python 3.12 to match [CI](../.github/workflows/ci.yml).

## Refresh the catalogue

[The generator](../tools/generate_lemma_catalogue.py) resolves source links
from the registered functions and audits `prove_*` definitions. Duplicate
constructor names, unregistered functions and missing definitions cause
generation to fail. Run it when preparing a release or updating the index.

```bash
uv run --frozen python tools/generate_lemma_catalogue.py
uv run --frozen python tools/generate_lemma_catalogue.py --check
```

Review and commit the generated [catalogue](../LEMMA_CATALOGUE.md). The
[ordinary test](../tests/test_catalogue_sync.py) allows new proofs to wait
for the next refresh, but checks the existing rows against current labels.
The [release workflow](../.github/workflows/release.yml) requires an exact
match with `--check`. Generation reads Python sources and registries. Use the
[database audit](#audit-the-proof-labels) to establish actual proof coverage.
