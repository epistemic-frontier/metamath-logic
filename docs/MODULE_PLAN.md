# How the logic package fits together

[Start here](../README.md) · [Lemma catalogue](../LEMMA_CATALOGUE.md) · [Authoring guide](../AUTHORING_STYLE_GUIDE.md)

## Follow a theorem through the build

1. Look up the `set.mm` label in the [catalogue](../LEMMA_CATALOGUE.md).
   The **Category** column identifies the registry. The **Source module** link
   opens the function that constructs the proof.
2. The [propositional registry](../src/logic/propositional/hilbert/theorems.py)
   and [predicate registry](../src/logic/predicate/hilbert/theorems.py)
   map labels to constructors. A constructor runs against `System` or
   `PredicateSystem` and returns a `Proof` with a statement and ordered steps.
3. [`build(ctx)`](../src/logic/build.py) uses the prelude's symbols, emits
   syntax and axioms, and translates the steps into Metamath proof labels.
   Predicate proofs can refer to propositional results. The two systems share
   an interner and a name resolver.
4. ProofScaffold links the prelude and logic units, writes
   `target/metamath-logic_full.mm` and runs `mmverify`. For a downstream
   dependency, check `mm.export(...)` in the builder. A label can occur in the
   database without being available through `ctx.deps`.

## Reading the counts

| Count | What it measures |
| ---: | --- |
| 1,779 | [Propositional](PROPOSITIONAL_HILBERT_MODULES.md) constructors |
| 902 | [Predicate](PREDICATE_HILBERT_MODULES.md) constructors, including `wel` |
| 2,681 | Distinct registry labels, all emitted as `$p` statements |
| 2,684 | Proofs in the linked database, including `idi`, `a1ii` and `weq` from the builder |
| 5,341 | Labels in the **logic unit** reported by ProofScaffold 0.0.10, including axioms and hypotheses |

Two of the proofs establish syntax. `weq` and `wel` prove well-formedness
(`wff`) for equality and membership. The other proofs have typecode `|-`.
Counting only `|-` statements misses both syntax proofs. Counting all linked
labels also includes the prelude. See the [database audit](ENGINEERING_GUARDRAILS.md#audit-the-proof-labels)
for a reproducible check.

## Changes since v0.0.7

| Change | Consequence |
| --- | --- |
| [Typed predicate binders](https://github.com/epistemic-frontier/metamath-logic/pull/8) | A binder requires a declared `setvar`. Equality and membership use class syntax through `cv`. Rebuild consumers against the new frames. |
| [Downstream scope checks](https://github.com/epistemic-frontier/metamath-logic/pull/9) | The compatibility run replays the built database with a verifier that rejects inactive or duplicate floating hypotheses. |
| [Unicode authoring](https://github.com/epistemic-frontier/metamath-logic/pull/10) | CI checks repository formula literals. Parser aliases and canonical ASCII output remain available. |
| [Predicate axiom registry](https://github.com/epistemic-frontier/metamath-logic/pull/11) | Emission and proof lowering share compiled templates for `ax-4` through `ax-13`. A regression test also checks their hypotheses and disjointness conditions. |

For the upstream snapshot, historical ranges and differences in the formulas,
see the [migration guide](LOGIC_MIGRATION_GUIDE.md).
