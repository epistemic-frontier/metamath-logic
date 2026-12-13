# Migrating to the current logic package

[Package overview](../README.md) · [Module map](MODULE_PLAN.md) · [Authoring guide](../AUTHORING_STYLE_GUIDE.md)

## Updating a consumer from v0.0.7

The source checkout includes [changes since the tag](MODULE_PLAN.md#changes-since-v007).
The distribution name is `metamath-logic`, the Python package is `logic` and
the dependency key in a builder is `ctx.deps["metamath-logic"]`. Use the
[checkout instructions](../README.md#installation) to reproduce the current
behavior.

| If your code does this | Update it this way |
| --- | --- |
| Treats a binder as a formula variable | Use a declared `setvar` such as `x` and a `wff` body. Check the [predicate signatures](PREDICATE_HILBERT_MODULES.md#predicate-sorts-and-scope). |
| Reuses `predicate.wx` or declares a second `$f` for `ph` | Import the `setvar` typecode and create a fresh local floating hypothesis for your binder. Keep the ambient `wph`. See the [consumer example](PREDICATE_HILBERT_MODULES.md#a-downstream-binder). |
| Applies `wceq` or `wcel` directly to two set variables | Supply `cv` for each operand or use the derived `weq` or `wel` syntax proof. |
| Maintains a second token array for a predicate axiom | Use the [compiled registry](PREDICATE_HILBERT_MODULES.md#one-registry-for-predicate-axioms) and preserve the distinct-variable pairs and hypothesis order. |
| Contributes formulas like `ph -> ps` | Write `φ → ψ` in repository proofs. Existing clients can continue to parse ASCII. Keep labels and token-level data in their canonical spellings. |

Rebuild dependent units against the updated frames. Old proof stacks can
have the right labels and the wrong argument types. Run the
[locked build and consumer checks](../README.md#verification) in this
repository before verifying the downstream package.

## Source snapshot

Migration references use the [`set.mm` snapshot at `59f52f8`](https://github.com/metamath/set.mm/blob/59f52f87ddf500a370960ae6faeeb472503a9c86/set.mm)
synchronized on 2026-07-16. The line numbers below refer to this file.
Use theorem labels when comparing another revision.

The SHA-256 of the file is
`c95aaddc1ddd765352f8e8ffab89ab434f1de0cf50bd32651b85c9760bf5e25b`.
It matches `SOURCE_HASH` in [dv_contracts.py](../src/logic/dv_contracts.py).
When updating the snapshot, regenerate the active distinct-variable
relations from the same source and recheck the section boundaries.

| Snapshot lines | Material | Location in the package |
| ---: | --- | --- |
| 312–24,984 | Begin and end markers for `set-pred.mm` | Prelude and logic together |
| 1–649 | Foundation and early helpers | Prelude supplies the ambient frame. Logic builds `idi` and `a1ii` with local hypotheses. |
| 650–702 | `ax-mp` and `ax-1` through `ax-3` | [Builder](../src/logic/build.py) and [propositional schemas](../src/logic/propositional/hilbert/axioms.py) |
| 707–1,632 | Implication | [implication.py](../src/logic/propositional/hilbert/implication.py) |
| 1,633–2,411 | Negation | [negation.py](../src/logic/propositional/hilbert/negation.py) and earlier proofs in other modules |
| 2,412–4,049 | Equivalence | [equivalence.py](../src/logic/propositional/hilbert/equivalence.py) |
| 4,050–7,377 | Conjunction | [conjunction.py](../src/logic/propositional/hilbert/conjunction.py) |
| 7,378–12,174 | Disjunction and further connectives | [Propositional modules](PROPOSITIONAL_HILBERT_MODULES.md) |
| 12,175–12,795 | Truth constants and tables | [constants.py](../src/logic/propositional/hilbert/constants.py) and predicate syntax |
| 12,796–14,760 | Adders, alternative axiomatizations and Stoic logic | [Propositional modules](PROPOSITIONAL_HILBERT_MODULES.md) |
| 14,761–24,984 | Predicate calculus with equality | [Predicate modules](PREDICATE_HILBERT_MODULES.md) |

## Differences from the snapshot

- The logic database contains all **2,683** proof labels in the snapshot's
  `set-pred.mm` region. The additional proof `pm2.65ni` occurs later in that
  snapshot at line 761,769. This accounts for **2,684** proofs by source
  location. The [registry counts](MODULE_PLAN.md#reading-the-counts)
  describe the same proofs by construction method.
- In the snapshot, `df-tru` uses `∀ x x = x` on both sides of an implication.
  The [local schema](../src/logic/propositional/hilbert/axioms.py) uses `φ`
  in both positions. Logic places `wal`, `cv` and `wceq` with predicate syntax.
- A schematic variable can have a different public name in the linked file.
  For `ax-5`, compare the upstream pair `x` and `ph` with `vx.wal` and `ph`.
  When auditing a port, compare the conclusion, ordered mandatory hypotheses
  and disjoint-variable conditions under the same renaming. Matching labels
  alone cannot establish that two assertions have the same meaning.

## Porting another proof

Look up the assertion and active hypotheses in the chosen snapshot. Check
whether the [catalogue](../LEMMA_CATALOGUE.md) already has its label.
Follow the [proof example](../AUTHORING_STYLE_GUIDE.md#write-a-proof) and
register the constructor once. Use the [verification checklist](ENGINEERING_GUARDRAILS.md)
to check the dependency chain, the resulting `$p` and the stability of any
public bindings.
