"""Check both authoring and the mandatory hypotheses seen by Metamath."""

from __future__ import annotations

from io import StringIO
from pathlib import Path
from unittest.mock import patch

import pytest
from skfd.authoring.dsl import DEFAULT_REQUIRE, Constructor, compile_wff
from skfd.authoring.emit import emit_lowered_lemmas
from skfd.authoring.parsing import wff
from skfd.authoring.typing import CLS, SETVAR, WFF, PreludeTypingError
from skfd.core.symbols import SymbolInterner
from skfd.driver.runner import DriverRunner
from skfd.proof import ProofBuilder
from skfd.verifier import mmverify

import logic.build as logic
from logic.predicate.hilbert import SETMM_TO_PREDICATE_AXIOMS, PredicateSystem, make
from logic.predicate.hilbert._structures import (
    All,
    Cv,
    Elem,
    Eq,
    Exists,
    Imp,
    Wsb,
    phi,
    psi,
    t,
    x,
    y,
)
from logic.predicate.hilbert.theorems import SETMM_TO_PREDICATE_THEOREMS
from logic.propositional.hilbert import make as make_propositional


@pytest.fixture
def system() -> PredicateSystem:
    return make(interner=SymbolInterner())


@pytest.mark.parametrize("op", ["A.", "∀", "E.", "∃", "E!", "∃!", "E*", "∃*", "F/", "Ⅎ"])
def test_binder_signature_and_use(system: PredicateSystem, op: str) -> None:
    spec = DEFAULT_REQUIRE.spec_for(Constructor(op, 2))
    assert spec is not None and spec.sig.in_sorts == (SETVAR, WFF)
    assert spec.sig.out_sort == WFF
    pb = ProofBuilder(system, "sorts")
    pb.hyp("valid", f"{op} x φ")
    with pytest.raises(PreludeTypingError, match="argument 1: expected sort='setvar'"):
        pb.hyp("wrong-binder", f"{op} φ ψ")
    with pytest.raises(PreludeTypingError, match="argument 2: expected sort='wff'"):
        pb.hyp("wrong-body", f"{op} x y")
    assert len(pb.steps) == 1


def test_parsed_atoms_stay_inside_binders(system: PredicateSystem) -> None:
    for text, expr in (
        ("∀ x x = y", All(x, Eq(x, y))),
        ("∀ x ∃ y x ∈ y", All(x, Exists(y, Elem(x, y)))),
        ("[ t / x ] x e. y", Wsb(t, x, Elem(x, y))),
        ("∀ x x = y → ψ", Imp(All(x, Eq(x, y)), psi)),
    ):
        assert system.compile(wff(text)) == system.compile(expr)
    assert system.compile(Eq(Cv(x), Cv(y))) == system.compile(Eq(x, y))
    assert system.compile(Elem(Cv(x), Cv(y))) == system.compile(Elem(x, y))


def test_reject_cross_sort_substitutions(system: PredicateSystem) -> None:
    for expr in (
        All(Imp(phi, psi), phi),
        Exists(Cv(x), phi),
        Wsb(phi, x, psi),
        Wsb(t, psi, phi),
        Wsb(t, x, y),
        Imp(x, phi),
        Eq(phi, y),
        Elem(x, psi),
        Cv(phi),
        x,
        Cv(x),
    ):
        with pytest.raises(PreludeTypingError, match="expected sort"):
            system.compile(expr)


def test_signature_checks_are_local_to_predicate_environment(system: PredicateSystem) -> None:
    env, registry = system.author_env(origin_module_id="client")
    good = compile_wff(All(x, phi), env=env, registry=registry)
    assert good.sort == WFF
    for expr in (All(phi, psi), All(Cv(x), phi), Imp(x, phi)):
        with pytest.raises(PreludeTypingError, match="expected sort"):
            compile_wff(expr, env=env, registry=registry)

    # The propositional system has no object-variable namespace.
    prop = make_propositional(interner=system.interner)
    assert prop.compile(Imp(x, phi)).sort == WFF


def test_entire_predicate_registry_compiles(system: PredicateSystem) -> None:
    for label, constructor in SETMM_TO_PREDICATE_THEOREMS.items():
        proof = constructor(system)
        assert proof.name == label
        assert proof.statement.sort == WFF


def test_predicate_axiom_templates_match_emitted_frames(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Include even the axioms not referenced by this small proof closure.
    monkeypatch.setattr(logic, "SETMM_TO_HILBERT_LEMMAS", {})
    monkeypatch.setattr(
        logic, "SETMM_TO_PREDICATE_THEOREMS", {"wel": SETMM_TO_PREDICATE_THEOREMS["wel"]}
    )
    runner = DriverRunner(Path(logic.__file__).resolve().parents[1], tmp_path)
    with (
        patch.object(
            PredicateSystem,
            "compile_axioms",
            autospec=True,
            side_effect=PredicateSystem.compile_axioms,
        ) as compile_schemas,
        patch.object(logic, "emit_lowered_lemmas", wraps=emit_lowered_lemmas) as lower,
    ):
        runner.execute_all()
    compile_schemas.assert_called_once()
    (provider,) = [
        call.args[1]
        for call in lower.call_args_list
        if isinstance(call.args[1], logic._PredicateEmissionProvider)
    ]
    templates = provider.compile_axioms()
    symbols = provider.interner.symbol_table()
    runner.verify_package("metamath-logic", conformance_level=1)
    exports = runner.exports_by_pkg["metamath-logic"]
    db = mmverify.MM()
    db.read(mmverify.toks(StringIO((tmp_path / "metamath-logic_full.mm").read_text("ascii"))))

    assert set(SETMM_TO_PREDICATE_AXIOMS) == {f"ax-{n}" for n in range(4, 14)}
    for label in SETMM_TO_PREDICATE_AXIOMS:
        assert label in exports
        kind, (distinct, floating, essential, conclusion) = db.labels[label]
        assert kind == "$a" and not essential
        template = [symbols[token].local_name for token in templates[label].tokens]
        # Freeze the historical public bindings independently of the emitter.
        bindings = {
            name: "vx.wal"
            if name == "x" and label in {"ax-5", "ax-10", "ax-11"}
            else f"v{name}.{label.replace('-', '')}"
            for name in ("x", "y", "z")
            if name in template
        }
        assert set(bindings.values()) <= exports.keys()
        assert conclusion == ["|-", *(bindings.get(name, name) for name in template)], label
        assert list(floating) == [
            *((WFF, name) for name in ("ph", "ps") if name in template),
            *((SETVAR, name) for name in bindings.values()),
        ], label
        assert distinct == ({("ph", "vx.wal")} if label == "ax-5" else set()), label


def test_emitted_frames_and_substitutions(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Link a small closed registry through the real builder. CI verifies the full library.
    subset = {name: SETMM_TO_PREDICATE_THEOREMS[name] for name in ("wel", "alim", "ax6v", "ax8v")}
    monkeypatch.setattr(logic, "SETMM_TO_HILBERT_LEMMAS", {})
    monkeypatch.setattr(logic, "SETMM_TO_PREDICATE_THEOREMS", subset)
    runner = DriverRunner(Path(logic.__file__).resolve().parents[1], tmp_path)
    runner.execute_all()
    runner.verify_package("metamath-logic", conformance_level=1)
    assert SETVAR not in runner.exports_by_pkg["metamath-prelude"]
    assert {SETVAR, CLS, "A.", "E.", "wal", "wex"} <= runner.exports_by_pkg["metamath-logic"].keys()

    database = (tmp_path / "metamath-logic_full.mm").read_text(encoding="ascii")
    # A consumer introduces a local $f after the logic unit's scope closes.
    local = "${ test.vx $f setvar x $. "
    good = "bound $p wff A. x E. x ph $= wph test.vx wex test.vx wal $. "
    db = mmverify.MM()
    db.read(mmverify.toks(StringIO(database + local + good + "$}")))

    def sorts(label: str) -> list[str]:
        return [sort for sort, _ in db.labels[label][1][1]]

    for label in ("wal", "wex", "weu", "wmo", "wnf", "ax-gen", "df-ex", "df-nf", "df-eu"):
        assert sorts(label) == [WFF, SETVAR], label
    assert sorts("wsb") == [WFF, SETVAR, SETVAR]
    assert sorts("df-mo") == [WFF, SETVAR, SETVAR, SETVAR]
    assert sorts("df-sb") == [WFF, SETVAR, SETVAR, SETVAR, SETVAR]
    assert sorts("alim") == [WFF, WFF, SETVAR]
    assert sorts("ax8v") == [SETVAR] * 3
    assert sorts("cv") == [SETVAR]
    assert db.labels["cv"][1][3][0] == CLS
    for label in ("wceq", "wcel"):
        assert sorts(label) == [CLS, CLS]
    for label in ("weq", "wel"):
        assert db.labels[label][0] == "$p"
        assert sorts(label) == [SETVAR, SETVAR]
    for number in range(4, 14):
        label = f"ax-{number}"
        for sort, var in db.labels[label][1][1]:
            assert sort == (WFF if var in {"ph", "ps"} else SETVAR), label

    # Both of these syntax proofs passed against the former wff placeholders.
    for op, label in (("A.", "wal"), ("E.", "wex")):
        bad = f"bad $p wff {op} ( ph -> ps ) ch $= wch wph wps wi {label} $."
        with pytest.raises(mmverify.MMError, match="setvar"):
            mmverify.MM().read(mmverify.toks(StringIO(database + bad)))

    # Typed substitution still has to satisfy the independent ax-5 DV constraint.
    bad_dv = "bad $p |- ( A. x ph -> A. x A. x ph ) $= wph test.vx wal test.vx ax-5 $. "
    with pytest.raises(mmverify.MMError, match="disjoint violation"):
        mmverify.MM().read(mmverify.toks(StringIO(database + local + bad_dv + "$}")))
