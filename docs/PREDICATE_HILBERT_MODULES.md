# Predicate Hilbert Modules

This is the current module map for first-order predicate calculus with equality
in `logic.predicate.hilbert`. The package owns quantifiers, equality,
membership, not-free reasoning, substitution, and predicate axiom schemes.

## Architecture

```text
logic/predicate/hilbert/
  __init__.py       # public PredicateSystem facade and axiom-label map
  _builtins.py      # interned predicate tokens
  _structures.py    # Expr variables and constructors
  _internal.py      # compilation/application implementation
  axioms.py         # ax-4 through ax-13 Expr schemas
  lemmas.py         # predicate proofs and migration map
  definitions.py    # additional predicate proofs and migration map
  theorems.py       # frozen legacy bucket and aggregate registry
```

Consumers import `PredicateSystem` from the package facade. Python expressions
use the identifiers `AX4` through `AX13`. The exported assertions keep the
set.mm labels `ax-4` through `ax-13`.

## Current status

- `SETMM_TO_PREDICATE_THEOREMS` contains 902 proofs.
- Predicate syntax and axioms are integrated into `logic.build`.
- Every predicate registry proof is emitted; none is registered-only.
- Predicate theorem constructors live in `lemmas.py` and `definitions.py`.
  `theorems.py` merges their `MIGRATION_THEOREMS` maps with the frozen
  `_LEGACY_PREDICATE_THEOREMS` bucket and rejects duplicate labels.
- Together with 1,779 propositional registry proofs, the build declares all
  2,681 registry proofs.

The complete source audit finds 2,681 unique `prove_*` constructors, all in the
registries, with 0 support-only and 0 uncovered. All 902 predicate entries
are emitted as proofs, including the syntax theorem `wel`.

## Predicate sorts and scope

ProofScaffold supplies the Python sort names `WFF`, `SETVAR` and `CLS`.
The ambient `metamath-prelude` frame supplies `wff`, `|-`, propositional
variables, `wn` and `wi`. Logic declares and exports the Metamath constants
`setvar` and `class` and the predicate syntax that consumes them. This keeps
the current foundation boundary from
[Project 027](https://github.com/epistemic-frontier/proof-scaffold/blob/d7c095fe00470c39a82cf4195d8dc7fc300fd824/projects/027-prelude-boundary-rfc.zh.md).
Declaring an object variable carries no ZF axiom.

| Expression | Argument sorts in expression order | Result |
| --- | --- | --- |
| `A. x ph`, `E. x ph`, `E! x ph`, `E* x ph`, `F/ x ph` | `setvar`, `wff` | `wff` |
| `[ y / x ] ph` | `setvar`, `setvar`, `wff` | `wff` |
| `cv` applied to `x` | `setvar` | `class` with the same token `x` |
| `A = B`, `A e. B` | `class`, `class` | `wff` |

The predicate authoring environment uses the explicit variable pool in
[`_structures.py`](../src/logic/predicate/hilbert/_structures.py). The current
set variables are `x y z t w u v s f g`. Other variable names denote formula
metavariables. A name does not become a set variable by appearing after a
quantifier. Use `PredicateSystem.compile` or `ProofBuilder` for complete
statements. The generic parser builds an expression before sort checking.
Atomic equality and membership bind inside a quantifier or substitution,
so `∀ x x = y` has body `x = y`.

The authoring fragment supports set variables in atomic predicates, with
implicit or explicit `cv`. The syntax proofs `weq` and `wel` apply `cv` to
both operands and then apply `wceq` or `wcel`. General class expressions
are outside this fragment.

For a linked unit use `ctx.deps["metamath-logic"]["setvar"]` as the typecode
for a new local floating hypothesis. A logic-local `$f` expires when its
block closes. Given the ambient `wph` and a declared variable `x`, a consumer
can prove the following in its own block.

```metamath
${
  local.vx $f setvar x $.
  local.ex $p wff E. x ph $= wph local.vx wex $.
$}
```

The order of mandatory hypotheses follows declaration order, hence the
body proof comes first here. Distinct-variable conditions remain separate.
For example, `ax-5` still requires its body and the quantified variable to
be disjoint. Rebuild dependent artifacts against the new frames. A proof
using a formula as a binder could pass the former declarations.

## Boundaries

- The predicate package owns `wal`, `cv`, and `wceq`, although set.mm first
  introduces them before its main predicate section for `df-tru`.
- `e.` is predicate syntax here; later set-theory axioms supply its set-theoretic
  content.
- Alternative predicate axiomatizations remain derivability results in the
  standard Hilbert environment, not separate proof kernels.

Verify the integrated package with:

```bash
uv run --no-sync skfd verify --level 1 metamath-logic
```
