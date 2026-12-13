#!/usr/bin/env bash
# Run after the locked skfd build. This override lasts for one invocation.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -s target/metamath-logic_full.mm ]]; then
    echo 'Run uv run --frozen skfd verify --level 1 metamath-logic first.' >&2
    exit 1
fi

# ProofScaffold #102 checks active hypotheses in both proof encodings.
revision=6804843c100f7609259e856f8e41880820cde61b
uv run --frozen --with "proof-scaffold @ git+https://github.com/epistemic-frontier/proof-scaffold.git@$revision" \
    python -m pytest -q tests/test_*.py tests/check_mmverify.py
