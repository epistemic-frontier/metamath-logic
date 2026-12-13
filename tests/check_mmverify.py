"""Replay the locked build with the scope-aware verifier in tools/check_mmverify.sh."""

from __future__ import annotations

from io import StringIO
from pathlib import Path

import pytest
from skfd.verifier import mmverify


@pytest.fixture(scope="module")
def database() -> str:
    return Path("target/metamath-logic_full.mm").read_text(encoding="ascii")


def replay(database: str, consumer: str) -> None:
    mmverify.MM().read(mmverify.toks(StringIO(database + "\n" + consumer)))


def test_local_binder_and_ambient_wph(database: str) -> None:
    replay(database, "${ local.vx $f setvar x $. ok $p wff A. x ph $= wph local.vx wal $. $}")


@pytest.mark.parametrize(
    ("consumer", "diagnostic"),
    [
        ("${ extra $f wff ph $. bad $p wff ph $= extra $. $}", r"already defined.*ph"),
        ("bad $p wff A. x ph $= wph predicate.wx wal $.", r"active \$f.*x"),
        (
            "${ local.vx $f setvar x $. bad $p wff A. x ph $= wph predicate.wx wal $. $}",
            r"inactive hypothesis.*predicate\.wx",
        ),
    ],
)
def test_invalid_consumer(database: str, consumer: str, diagnostic: str) -> None:
    with pytest.raises(mmverify.MMError, match=diagnostic):
        replay(database, consumer)
