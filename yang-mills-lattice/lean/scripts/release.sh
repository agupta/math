#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.28.0"
grep -Fxq 'rev = "v4.28.0"' lakefile.toml
grep -Fxq 'warningAsError = true' lakefile.toml
shopt -s globstar
if grep -nE '\b(sorry|admit|axiom)\b' YangMillsLattice/**/*.lean YangMillsLattice.lean Checks.lean; then
  exit 1
else
  test "$?" -eq 1
fi
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake build
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake env lean -DwarningAsError=true Checks.lean
