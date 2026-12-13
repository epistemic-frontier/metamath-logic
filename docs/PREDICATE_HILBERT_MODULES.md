# Predicate Hilbert modules

[Module map](MODULE_PLAN.md) · [Consumer migration](LOGIC_MIGRATION_GUIDE.md) · [Catalogue](../LEMMA_CATALOGUE.md)

[`PredicateSystem`](../src/logic/predicate/hilbert/__init__.py) compiles formulas
for first-order logic with equality. It supports quantifiers, membership,
substitution and not-free reasoning. Membership supplies a language for later
set theory. Declaring a set variable introduces no ZF axiom.

## Predicate sorts and scope

The prelude supplies `wff`, `|-`, propositional variables and their floating
hypotheses, `wn` and `wi`. Logic declares and exports `setvar` and `class`.
The Python names for the three expression sorts are `WFF`, `SETVAR` and `CLS`.

| Authoring expression | Inputs in expression order | Result | Syntax label |
| --- | --- | --- | --- |
| `∀ x φ`, `∃ x φ`, `∃! x φ`, `∃* x φ`, `Ⅎ x φ` | `setvar`, `wff` | `wff` | `wal`, `wex`, `weu`, `wmo`, `wnf` |
| `[ t / x ] φ` | `setvar`, `setvar`, `wff` | `wff` | `wsb` |
| `Cv(x)` | `setvar` | `class` with the same token | `cv` |
| `x = y`, `x ∈ y` | `class`, `class` after conversion | `wff` | `wceq`, `wcel` |

[`SETVAR_NAMES`](../src/logic/predicate/hilbert/_structures.py) declares
`x y z t w u v s f g`. The predicate environment treats other bare variables
as formula metavariables. Parsing builds an expression. Compilation checks
the sorts, so `∀ φ ψ` fails at the binder and `∀ x y` fails at the body.
These checks are local to the predicate environment.

```python
from skfd.authoring.parsing import wff
from skfd.core.symbols import SymbolInterner
from logic.predicate.hilbert import make

system = make(interner=SymbolInterner())
formula = system.compile(wff("∀ x x = y"))
symbols = system.interner.symbol_table()
print(" ".join(symbols[t].local_name for t in formula.tokens))
```

This prints `A. x x = y`. The equality lies inside the quantifier.
In `∀ x x = y → ψ` the implication is outside it. Write `∀ x ( x = y → ψ )`
to quantify the implication.

The authoring fragment accepts set variables as operands of equality and
membership. The compiler inserts `cv` where a class is expected. A proof of
`weq` or `wel` applies `cv` to both operands, then `wceq` or `wcel`.
General class expressions are outside this fragment.

## A downstream binder

Use `ctx.deps["metamath-logic"]["setvar"]` as the typecode for a fresh local
floating hypothesis. The linked database declares `x` and keeps the prelude's
`wph` active. A consumer can append the following block.

```metamath
${
  local.vx $f setvar x $.
  local.all $p wff A. x ph $= wph local.vx wal $.
  local.ex $p wff E. x ph $= wph local.vx wex $.
$}
```

The expression writes the binder first. The proof supplies the body first
because `wph` was declared before the binder's floating hypothesis in each
syntax assertion. A floating hypothesis expires with its block, even if the
label is still known. Reusing `predicate.wx` after the logic block closes
or declaring another active `$f` for `ph` is invalid. See the
[consumer tests](../tests/check_mmverify.py).

## One registry for predicate axioms

[`PREDICATE_AXIOMS`](../src/logic/predicate/hilbert/axioms.py) associates
each `set.mm` label from `ax-4` through `ax-13` with its expression and
ordered set-variable bindings. Each entry reads its distinct-variable pairs
from [`ACTIVE_DV_PAIRS`](../src/logic/dv_contracts.py).

[The builder](../src/logic/build.py) reserves the public variables to keep
their declaration order stable and calls `PredicateSystem.compile_axioms()`
once. Emission binds the schematic variables to their public names. When
translating proof references, the lowerer uses the same compiled formulas
with the original schematic names.

For example, `ax-5` has template `φ → ∀ x φ` and requires `ph` and `x` to be
disjoint. The emitter reuses the binder of `wal`, producing this local block.

```metamath
${
$d ph vx.wal $.
ax-5 $a |- ( ph -> A. vx.wal ph ) $.
$}
```

A verifier accepts an axiom as given. The [frame regression test](../tests/test_predicate_sorts.py)
therefore compares every emitted axiom with the template seen by proof
lowering, including unused axioms. It checks the formula after renaming,
floating hypothesis types and order, exports and the exact `$d` pairs.

## Finding predicate proofs

[`SETMM_TO_PREDICATE_THEOREMS`](../src/logic/predicate/hilbert/theorems.py)
merges the legacy registry with `MIGRATION_THEOREMS` in
[lemmas.py](../src/logic/predicate/hilbert/lemmas.py) and
[definitions.py](../src/logic/predicate/hilbert/definitions.py). It rejects
duplicate labels. For example, `alimi` lives in the former and `equvini` in
the latter. Some legacy entries such as `ax13b` use constructors in
propositional modules. Follow the [catalogue](../LEMMA_CATALOGUE.md) for
their exact locations.

The entry `wel` provides the statement of a syntax proof emitted separately
by the builder. The other predicate constructors provide proofs of `|-`
statements. The generalization rule `ax-gen` and the definitions `df-ex`,
`df-nf`, `df-mo`, `df-eu` and `df-sb` have their own frames in the builder.
