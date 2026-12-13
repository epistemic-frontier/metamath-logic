# Authoring proofs in metamath-logic

[Package overview](README.md) · [Module map](docs/MODULE_PLAN.md) · [Verification](README.md#verification)

Start with a `set.mm` label. Search the [catalogue](LEMMA_CATALOGUE.md) for
its constructor, then follow the source link to the proof. Use the same label
in the registry, the `ProofBuilder` name and any `ref=` that invokes it.

## Write a proof

The inference `a1i` derives `ψ → φ` from `φ`. This runnable example reconstructs
[the existing proof](src/logic/propositional/hilbert/implication.py) and
compares its conclusion with the registered one.

```python
from skfd.core.symbols import SymbolInterner
from skfd.proof import ProofBuilder
from logic.propositional.hilbert import make
from logic.propositional.hilbert.theorems import SETMM_TO_HILBERT_LEMMAS

system = make(interner=SymbolInterner())
builder = ProofBuilder(system, "a1i")
given = builder.hyp("a1i.1", "φ")
axiom = builder.ref("s1", "φ → ( ψ → φ )", ref="ax-1")
result = builder.mp("s2", given, axiom)
proof = builder.build(result)

registered = SETMM_TO_HILBERT_LEMMAS["a1i"](system)
assert proof.statement == registered.statement
```

- `hyp` introduces a local hypothesis. Retain the returned value for later steps.
- `ref` records a dependency and the formula you expect after substitution.
  For an inference with hypotheses, pass earlier results from this builder in
  the required order. The `note=` argument is commentary.
- `mp` takes the antecedent and the implication. It records an `apply` step
  with `ref="mp"`. The builder emits the corresponding Metamath rule as `ax-mp`.
- `build` returns the proof object. The [full verification run](README.md#verification)
  checks that references resolve and the proof works in the linked database.

For a new theorem, wrap the steps in a `prove_*` function receiving the
system. Construct the system once per build. Use each proof's own builder
for its steps. Prefer structured steps that can be translated to Metamath.
Keep stubs and experimental proofs out of the registries and exports.

## Choose the module and register the label

| Material | Where to edit |
| --- | --- |
| Propositional theorem | Choose the [category](docs/PROPOSITIONAL_HILBERT_MODULES.md) by the statement's `set.mm` section. Keep inference and deduction variants with their closed form. |
| Predicate theorem | Choose [lemmas.py](src/logic/predicate/hilbert/lemmas.py) or [definitions.py](src/logic/predicate/hilbert/definitions.py). Check the [predicate sorts](docs/PREDICATE_HILBERT_MODULES.md#predicate-sorts-and-scope). |
| Propositional schema | Use an `Expr` in [axioms.py](src/logic/propositional/hilbert/axioms.py). |
| Predicate axiom | Keep the formula, label and ordered bindings together in [`PREDICATE_AXIOMS`](src/logic/predicate/hilbert/axioms.py). Check the [side conditions](docs/PREDICATE_HILBERT_MODULES.md#one-registry-for-predicate-axioms). |

Give each constructor one definition. For example, `pm2.18` maps to
`prove_pm2_18`. Reference other proofs by label so the category modules
can remain independent. Keep legacy constructors in place unless their
implementation needs to move.

Add new proof entries to the owning module's `MIGRATION_THEOREMS` and make
sure its aggregate imports that map. The [propositional](src/logic/propositional/hilbert/theorems.py)
and [predicate](src/logic/predicate/hilbert/theorems.py) aggregates reject
duplicates within each map merge. A [test](tests/test_proof_surface.py)
checks that the two registries are disjoint. The propositional
[lemmas.py](src/logic/propositional/hilbert/lemmas.py) remains a compatibility
shim. Keep package-local labels namespaced and document any public export
in [build.py](src/logic/build.py).

## Formula notation

Repository-owned formula literals **must use canonical Unicode**. The parser
accepts ASCII for compatibility. Keep set variables, `=`, substitutions and
operators without Unicode aliases in their existing form.

| Parser input | Repository spelling |
| --- | --- |
| `ph ps ch th ta et ze si rh mu la ka` | `φ ψ χ θ τ η ζ σ ρ μ λ κ` |
| `-> -. /\ \/ <-> T. F.` | `→ ¬ ∧ ∨ ↔ ⊤ ⊥` |
| `A. E. E! E* F/ e.` | `∀ ∃ ∃! ∃* Ⅎ ∈` |
| `-/\ -\/ \/_` | `⊼ ⊽ ⊻` |

Use `→`, `¬`, `∧` and `∨` even when the parser would accept `⇒`, `~`,
`&` and `|`. Separate tokens with whitespace or parentheses. Keep labels,
`ref=` values, step names, notes, Python identifiers and emission tokens
unchanged.

### Check or migrate formulas

```bash
uv run --frozen python tools/check_notation.py
```

[The checker](tools/check_notation.py) reports a file, line, token and
replacement. CI requires zero violations. It inspects formula arguments of
`hyp`, `ref`, `raw`, `_compile_str` and `wff`, including keyword arguments
and adjacent literals. It checks static parts of f-strings without evaluating
substitutions. Review formulas assembled at runtime separately.

Add `--fix` to rewrite unambiguous single-line literals in place. Review the
diff, edit any remaining adjacent strings or f-strings and rerun the check.
Only a dedicated parser compatibility test in `tests/test_*.py` may use the
exact trailing comment `# notation: allow-ascii` on the line ending the
formula argument. See [the equivalence tests](tests/test_notation.py).

### What reaches the database

The constructor registry resolves connective aliases through `@symbol`.
`NameResolver` canonicalizes variable aliases. The `used` list in
`target/metamath-logic_full.names.json` can therefore record `φ` as `ph`
while `→` appears only in the lexicon's `display` table. IR and emitted
`.mm` tokens remain ASCII. Keep the notation checker and equivalence tests
in sync with any new aliases.

## Build and export

[`build(ctx)`](src/logic/build.py) is the package entry point. Both systems
share `ctx.mm.interner` and the extended `ctx.names`. Resolve dependencies
with the distribution name, for example `ctx.deps["metamath-prelude"]["wff"]`.
Pass `SymbolId` values across unit boundaries and export through `mm.export`.

Use the system compiler for expressions and keep proof constructors independent
of builder internals. Reuse ambient floating hypotheses. Reserve explicit
bindings when a public frame requires a particular order, and keep distinct
variables scoped to the assertion or proof that requires them. A change to
the order of `$f` declarations can change a consumer's proof stack.

## Before opening a PR

Run the [verification commands](README.md#verification) and compare the
[emitted proof labels](docs/ENGINEERING_GUARDRAILS.md#audit-the-proof-labels)
with the registries. For a notation-only change, compare the generated
database and name mappings with a build from the same locked base. Refresh
the derived catalogue during [release preparation](docs/ENGINEERING_GUARDRAILS.md#refresh-the-catalogue).

For the underlying builder contract, see ProofScaffold's
[BuilderV2 reference](https://github.com/epistemic-frontier/proof-scaffold/blob/v0.0.10/references/009_builder-v2.md)
and [lowering implementation](https://github.com/epistemic-frontier/proof-scaffold/blob/v0.0.10/src/skfd/authoring/emit.py).
