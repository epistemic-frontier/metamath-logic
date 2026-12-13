# Propositional Hilbert modules

[Module map](MODULE_PLAN.md) · [Authoring guide](../AUTHORING_STYLE_GUIDE.md) · [Catalogue](../LEMMA_CATALOGUE.md)

The [`System` facade](../src/logic/propositional/hilbert/__init__.py) compiles
expressions and checks rule applications. The prelude provides `wn` and `wi`.
Logic supplies the remaining connective syntax, the
[axiom and definition schemas](../src/logic/propositional/hilbert/axioms.py)
and the emitted `ax-mp` rule. `ProofBuilder.mp` checks an application of that
rule during authoring.

## Finding a proof

Use [`SETMM_TO_HILBERT_LEMMAS`](../src/logic/propositional/hilbert/theorems.py)
for lookup by label. The [catalogue](../LEMMA_CATALOGUE.md) links to the exact
function, even when older proofs live outside the expected section.

| Topic | Examples | Where to look |
| --- | --- | --- |
| Implication and inference | `a1i`, `syl`, `id` | [implication.py](../src/logic/propositional/hilbert/implication.py) |
| Negation and contraposition | `mto`, `pm2.18i` | [negation.py](../src/logic/propositional/hilbert/negation.py) |
| Biconditionals | `biimpi` | [equivalence.py](../src/logic/propositional/hilbert/equivalence.py) |
| Conjunction | `simpl` | [conjunction.py](../src/logic/propositional/hilbert/conjunction.py) |
| Disjunction | `orc` | [disjunction.py](../src/logic/propositional/hilbert/disjunction.py) |
| Constants and truth tables | `truimtru` | [constants.py](../src/logic/propositional/hilbert/constants.py) |
| Half and full adders | `cad1` | [adder.py](../src/logic/propositional/hilbert/adder.py) |
| Alternative axiomatizations | `nic-dfneg` | [axiomatizations/nicod.py](../src/logic/propositional/hilbert/axiomatizations/nicod.py) |
| Stoic logic | `stoic1a`, `stoic3` | [stoic.py](../src/logic/propositional/hilbert/stoic.py) |

[syllogism.py](../src/logic/propositional/hilbert/syllogism.py) holds legacy
proofs. Place new `syl` variants with implication. The
[truth_tables.py](../src/logic/propositional/hilbert/truth_tables.py) placeholder
has an empty map. Alternative axiomatizations are proved within the same
Hilbert system.

## Adding a theorem

1. Put one `prove_*` constructor in the module for the statement's `set.mm`
   section. Keep related inference and deduction forms together. Use
   `ref="label"` for dependencies across modules.
2. Add the label to that module's `MIGRATION_THEOREMS` where available.
   [theorems.py](../src/logic/propositional/hilbert/theorems.py) combines the
   legacy mapping, `ADDER_MIGRATIONS` and the imported category maps. If a new
   category needs a map, include it in the merge and keep duplicate detection.
3. Leave [lemmas.py](../src/logic/propositional/hilbert/lemmas.py) as a
   compatibility import path. Check that the label resolves, the proof's
   name matches, and the [database audit](ENGINEERING_GUARDRAILS.md#audit-the-proof-labels)
   finds its `$p`.

## The truth constant

The propositional schema for `df-tru` uses `⊤ ↔ ( φ → φ )`. The upstream
snapshot substitutes a particular quantified equality for `φ`. Logic keeps
`⊤` and `⊥` nullary, so propositional proofs can run without object variables.
See the [snapshot comparison](LOGIC_MIGRATION_GUIDE.md#differences-from-the-snapshot).
