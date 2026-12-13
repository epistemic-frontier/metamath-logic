from __future__ import annotations

from pathlib import Path

import pytest
from skfd.authoring.parsing import wff
from skfd.core.symbols import SymbolInterner

from logic.predicate.hilbert import PredicateSystem
from logic.propositional.hilbert import _make_names
from tools.check_notation import check


def test_check_formula_arguments_only(tmp_path: Path) -> None:
    path = tmp_path / "step.py"
    path.write_text(
        """from skfd.authoring.parsing import wff as parse
"ph -> ps"
lb.ref("ph", "φ → ψ", ref="ph", note="ph -> ps")
lb.hyp("a", "p" "h → ψ")
lb.raw("b", expr_str=f"{body} -> θ")
parse(text="A. x ( x e. y )")
pb.ref("c", "φ <-> ψ", ref="ax-4")
wff("[ t / x ] x = y")
wff(f"{name}ph")
wff("photon")
# wff("ph")
""",
        encoding="utf-8",
    )
    errors = check(path)
    assert len(errors) == 5
    for line, token, replacement in (
        (4, "ph", "φ"),
        (5, "->", "→"),
        (6, "A.", "∀"),
        (6, "e.", "∈"),
        (7, "<->", "↔"),
    ):
        assert f"{path}:{line}: replace {token!r} with {replacement!r}" in errors


def test_fix_preserves_non_formula_arguments(tmp_path: Path) -> None:
    path = tmp_path / "step.py"
    path.write_text('lb.ref("ψ", "ph -> ps", ref="ph", note="->")\n', encoding="utf-8")
    assert check(path, fix=True) == []
    assert path.read_text(encoding="utf-8") == """lb.ref("ψ", 'φ → ψ', ref="ph", note="->")\n"""


def test_exception_is_local_to_compatibility_tests(tmp_path: Path) -> None:
    path = tmp_path / "step.py"
    path.write_text('wff("ph")  # notation: allow-ascii\nwff("ps")\n', encoding="utf-8")
    assert len(check(path)) == 2
    directory = tmp_path / "tests"
    directory.mkdir()
    fixture = path.rename(directory / "test_parser.py")
    assert check(fixture) == [f"{fixture}:2: replace 'ps' with 'ψ'"]


@pytest.mark.parametrize(
    ("ascii_formula", "unicode_formula"),
    [
        *zip("ph ps ch th ta et ze si rh mu la ka".split(), "φψχθτηζσρμλκ", strict=True),
        ("ph -> -. ps", "φ → ¬ ψ"),
        (r"( ph /\ ps ) <-> ( T. \/ F. )", "( φ ∧ ψ ) ↔ ( ⊤ ∨ ⊥ )"),
        ("A. x E. y x e. y", "∀ x ∃ y x ∈ y"),
        ("E! x ph", "∃! x φ"),
        ("E* x ph", "∃* x φ"),
        ("F/ x ph", "Ⅎ x φ"),
        ("[ t / x ] ph", "[ t / x ] φ"),
    ],
)
def test_parser_compatibility(ascii_formula: str, unicode_formula: str) -> None:
    system = PredicateSystem.make(interner=SymbolInterner(), names=_make_names())
    tokens = system.compile(wff(unicode_formula)).tokens
    assert tokens == system.compile(wff(ascii_formula)).tokens
    table = system.interner.symbol_table()
    assert all(table[token].local_name.isascii() for token in tokens)


def test_connectives_are_resolved_before_name_mapping() -> None:
    system = PredicateSystem.make(interner=SymbolInterner(), names=_make_names())
    assert system.compile(wff("φ → ψ")) == system.compile(wff("ph -> ps"))  # notation: allow-ascii
    used = system.names.used_mappings()["used"]
    assert {"kind": "Var", "alias": "φ", "canonical": "ph"} in used
    assert all(item["alias"] != "→" for item in used)
