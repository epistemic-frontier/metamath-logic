from __future__ import annotations

from collections.abc import Sequence

from skfd.authoring.dsl import Var, symbol
from skfd.authoring.formula import Class, Formula, Sort, Wff
from skfd.authoring.typing import CLS, SETVAR, WFF

from logic.propositional.hilbert._structures import And, Iff, Imp, Not, Or

from ._builtins import PredicateBuiltins
from ._builtins import cv as mk_cv
from ._builtins import elem as mk_elem
from ._builtins import eq as mk_eq
from ._builtins import eu as mk_eu
from ._builtins import exist as mk_exist
from ._builtins import forall2 as mk_forall2
from ._builtins import moeu as mk_moeu
from ._builtins import nf as mk_nf
from ._builtins import wsb as mk_wsb

# The parser supplies untyped Var nodes. Use the same declaration for parsed
# variables, constructor expressions and theorem floating hypotheses.
phi = Var(name="φ")
psi = Var(name="ψ")
chi = Var(name="χ")
th = Var(name="θ")
ta = Var(name="τ")
# Preserve the order of mandatory $f hypotheses in existing predicate proofs.
SETVAR_NAMES = ("x", "y", "z", "t", "w", "u", "v", "s", "f", "g")
x, y, z, t, w, u, v, s, f, g = map(Var, SETVAR_NAMES)


def variable_sort(canonical_name: str) -> Sort:
    return SETVAR if canonical_name in SETVAR_NAMES else WFF


# Binary forall constructor (variable + body)
@symbol(
    "A.",
    2,
    (SETVAR, WFF),
    WFF,
    notes="universal quantification",
    precedence=40,
    assoc="right",
    aliases=["∀"],
)
def All(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_forall2(b, xs[0], xs[1])


@symbol(
    "E.",
    2,
    (SETVAR, WFF),
    WFF,
    notes="existential quantification",
    precedence=40,
    assoc="right",
    aliases=["∃"],
)
def Exists(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_exist(b, xs[0], xs[1])


@symbol(
    "E!",
    2,
    (SETVAR, WFF),
    WFF,
    notes="there exists a unique (E!)",
    precedence=40,
    assoc="right",
    aliases=["∃!"],
)
def Eu(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_eu(b, xs[0], xs[1])


@symbol(
    "E*",
    2,
    (SETVAR, WFF),
    WFF,
    notes="there exists at most one (E*)",
    precedence=40,
    assoc="right",
    aliases=["∃*"],
)
def Mo(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_moeu(b, xs[0], xs[1])


@symbol(
    "F/",
    2,
    (SETVAR, WFF),
    WFF,
    notes="not free (F/)",
    precedence=40,
    assoc="right",
    aliases=["Ⅎ"],
)
def NF(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_nf(b, xs[0], xs[1])


@symbol("[", 3, (SETVAR, SETVAR, WFF), WFF, notes="proper substitution [ y / x ] ph", precedence=40)
def Wsb(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_wsb(b, xs[0], xs[1], xs[2])


# An unparenthesized atomic predicate is the body of a binder, as in
# "∀ x x = y" and "[ t / x ] x ∈ z". Bind it more tightly than the prefix.
@symbol("=", 2, (CLS, CLS), WFF, op="eq", notes="equality", precedence=50, assoc="none")
def Eq(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_eq(b, xs[0], xs[1])


@symbol("e.", 2, (CLS, CLS), WFF, notes="membership", precedence=50, assoc="none", aliases=["∈"])
def Elem(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Wff:
    return mk_elem(b, xs[0], xs[1])


@symbol("cv", 1, (SETVAR,), CLS, notes="class of setvar (cv)")
def Cv(b: PredicateBuiltins, xs: Sequence[Formula[Sort]]) -> Class:
    return mk_cv(b, xs[0])


__all__ = [
    "phi",
    "psi",
    "chi",
    "th",
    "ta",
    "x",
    "All",
    "Cv",
    "Eu",
    "Exists",
    "Eq",
    "Elem",
    "And",
    "Iff",
    "Imp",
    "Mo",
    "NF",
    "Not",
    "Or",
    "Wsb",
    "y",
    "z",
    "w",
    "t",
    "s",
    "u",
    "v",
    "f",
    "g",
]
