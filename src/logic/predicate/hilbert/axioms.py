from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from skfd.authoring.dsl import Axiom

from logic.dv_contracts import ACTIVE_DV_PAIRS

from ._structures import All, Elem, Eq, Imp, Not, phi, psi, x, y, z

# AX4: ∀ x ( φ → ψ ) → ( ∀ x φ → ∀ x ψ )
AX4: Axiom = Imp(All(x, Imp(phi, psi)), Imp(All(x, phi), All(x, psi)))

# AX5: φ → ∀ x φ
AX5: Axiom = Imp(phi, All(x, phi))

# AX6: ¬ ∀ x ¬ x = y
AX6: Axiom = Not(All(x, Not(Eq(x, y))))

# AX7: x = y → ( x = z → y = z )
AX7: Axiom = Imp(Eq(x, y), Imp(Eq(x, z), Eq(y, z)))

# AX8: x = y → ( x e. z → y e. z )
AX8: Axiom = Imp(Eq(x, y), Imp(Elem(x, z), Elem(y, z)))

# AX9: x = y → ( z e. x → z e. y )
AX9: Axiom = Imp(Eq(x, y), Imp(Elem(z, x), Elem(z, y)))

# AX10: ¬ ∀ x φ → ∀ x ¬ ∀ x φ
AX10: Axiom = Imp(Not(All(x, phi)), All(x, Not(All(x, phi))))

# AX11: ∀ x ∀ y φ → ∀ y ∀ x φ
AX11: Axiom = Imp(All(x, All(y, phi)), All(y, All(x, phi)))

# AX12: x = y → ( ∀ y φ → ∀ x ( x = y → φ ) )
AX12: Axiom = Imp(Eq(x, y), Imp(All(y, phi), All(x, Imp(Eq(x, y), phi))))

# AX13 (ax-13): ( ¬ x = y → ( y = z → ∀ x y = z ) )
AX13: Axiom = Imp(Not(Eq(x, y)), Imp(Eq(y, z), All(x, Eq(y, z))))


@dataclass(frozen=True)
class PredicateAxiom:
    label: str
    expression: Axiom
    # Pairs of schematic set variable and the existing or new floating label.
    setvars: tuple[tuple[str, str], ...]

    @property
    def distinct(self) -> tuple[tuple[str, str], ...]:
        return ACTIVE_DV_PAIRS.get(self.label, ())


# Declaration order fixes the mandatory stack order. Some schemas use wal's
# existing x binding. All others retain their public axiom-specific labels.
PREDICATE_AXIOMS = (
    PredicateAxiom("ax-11", AX11, (("x", "vx.wal"), ("y", "vy.ax11"))),
    PredicateAxiom("ax-10", AX10, (("x", "vx.wal"),)),
    PredicateAxiom("ax-4", AX4, (("x", "vx.ax4"),)),
    PredicateAxiom("ax-5", AX5, (("x", "vx.wal"),)),
    PredicateAxiom("ax-6", AX6, (("x", "vx.ax6"), ("y", "vy.ax6"))),
    PredicateAxiom("ax-12", AX12, (("x", "vx.ax12"), ("y", "vy.ax12"))),
    PredicateAxiom("ax-7", AX7, (("x", "vx.ax7"), ("y", "vy.ax7"), ("z", "vz.ax7"))),
    PredicateAxiom("ax-8", AX8, (("x", "vx.ax8"), ("y", "vy.ax8"), ("z", "vz.ax8"))),
    PredicateAxiom("ax-9", AX9, (("x", "vx.ax9"), ("y", "vy.ax9"), ("z", "vz.ax9"))),
    PredicateAxiom("ax-13", AX13, (("x", "vx.ax13"), ("y", "vy.ax13"), ("z", "vz.ax13"))),
)


def make_axioms() -> Mapping[str, Axiom]:
    return {spec.label: spec.expression for spec in PREDICATE_AXIOMS}


__all__ = [
    "AX4",
    "AX5",
    "AX6",
    "AX7",
    "AX8",
    "AX9",
    "AX10",
    "AX11",
    "AX12",
    "AX13",
    "make_axioms",
    "PREDICATE_AXIOMS",
]
