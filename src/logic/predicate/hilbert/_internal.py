from __future__ import annotations

from collections.abc import Mapping, Sequence
from functools import partial
from typing import TYPE_CHECKING, Any, cast

from skfd.authoring.dsl import (
    DEFAULT_BUILDERS,
    BuilderFn,
    Constructor,
    Expr,
    RequireRegistry,
    Var,
    compile_wff,
)
from skfd.authoring.formula import Formula, SetVar, Sort, Wff
from skfd.authoring.typing import (
    CLS,
    SETVAR,
    WFF,
    HypothesisAny,
    PreludeShapeError,
    PreludeTypingError,
    require_sort,
)
from skfd.core.symbols import SymbolId

from logic.propositional.hilbert._builtins import PropositionalBuiltins, try_parse_imp

from ._builtins import PredicateBuiltins, cv
from ._structures import SETVAR_NAMES, variable_sort

if TYPE_CHECKING:
    from . import PredicateSystem


def _apply_constructor(
    registry: RequireRegistry,
    setvars: frozenset[SymbolId],
    key: Constructor | str,
    builder: BuilderFn,
    builtins: PredicateBuiltins,
    args: Sequence[Formula[Sort]],
) -> Formula[Sort]:
    # Older builder registries expose names. Preserve exact constructor keys
    # when available, including the arity used to select the builder.
    ctor = Constructor(key, len(args)) if isinstance(key, str) else key
    op = ctor.name
    spec = registry.spec_for(ctor)
    if spec is None:
        raise PreludeTypingError(f"undeclared constructor {op!r}/{len(args)}")
    # The pinned DSL lowers all bare variables to wff atoms. Recover the sort
    # from the declaration, never from the position in which the atom occurs.
    checked = []
    for i, (arg, expected) in enumerate(zip(args, spec.sig.in_sorts, strict=True), 1):
        if arg.sort == WFF and len(arg.tokens) == 1 and arg.tokens[0] in setvars:
            arg = SetVar(SETVAR, arg.tokens)
        if expected == CLS and arg.sort == SETVAR:
            arg = cv(builtins, arg)
        require_sort(arg, expected, ctx=f"{op} argument {i}")
        checked.append(arg)
    result = builder(builtins, checked)
    require_sort(result, spec.sig.out_sort, ctx=f"{op} result")
    return result


def _predicate_builders(
    system: PredicateSystem,
    registry: RequireRegistry,
    origin_module_id: str,
    origin_ref: Any,
) -> dict[Constructor | str, BuilderFn]:
    """Check constructor calls in this environment only, including direct DSL calls."""
    setvars = frozenset(
        system.interner.intern(
            origin_module_id=origin_module_id,
            local_name=system.names.canonicalize("Var", name),
            kind="Var",
            origin_ref=origin_ref,
        )
        for name in SETVAR_NAMES
    )
    return {
        op: partial(_apply_constructor, registry, setvars, op, builder)
        for op, builder in DEFAULT_BUILDERS.all().items()
    }


def _compile(system: PredicateSystem, expr: Expr, *, ctx: str = "compile") -> Wff:
    env, registry = system.author_env()
    try:
        # A bare variable never passes through a constructor.
        if (
            isinstance(expr, Var)
            and variable_sort(system.names.canonicalize("Var", expr.name)) == SETVAR
        ):
            raise PreludeTypingError("statement: expected sort='wff', got sort='setvar'")
        result = compile_wff(expr, env=env, registry=registry)
        require_sort(result, WFF, ctx="statement")
        return result
    except Exception as e:
        raise PreludeTypingError(f"{ctx}: {e}") from e


def _compile_axioms(system: PredicateSystem) -> Mapping[str, Wff]:
    return {
        key: _compile(system, expr, ctx=f"compile_axiom[{key}]")
        for key, expr in system.axioms.items()
    }


def _apply(
    system: PredicateSystem,
    rule: str,
    hyps: Sequence[HypothesisAny],
    *,
    ctx: str,
) -> Wff:
    if rule != "mp" or len(hyps) != 2:
        raise PreludeTypingError(f"{ctx}: unsupported predicate rule {rule!r}")
    antecedent, implication = hyps
    require_sort(antecedent.body, WFF, ctx=f"{ctx} antecedent")
    require_sort(implication.body, WFF, ctx=f"{ctx} implication")
    shape = try_parse_imp(cast(PropositionalBuiltins, system.builtins), implication.body.tokens)
    if shape is None:
        raise PreludeShapeError(f"{ctx}: expected token shape '( phi -> psi )'")
    if antecedent.body.tokens != shape.phi:
        raise PreludeShapeError(f"{ctx}: antecedent mismatch (token-level)")
    return Wff("wff", shape.psi)
