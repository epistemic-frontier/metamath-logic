#!/usr/bin/env bash
# Run after the locked skfd build. Use the same locked verifier as the project build.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -s target/metamath-logic_full.mm ]]; then
    echo 'Run uv run --frozen skfd verify --level 1 metamath-logic first.' >&2
    exit 1
fi

uv run --frozen python -m pytest -q tests/test_*.py tests/check_mmverify.py
