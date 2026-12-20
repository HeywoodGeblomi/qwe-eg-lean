#!/usr/bin/env bash
# Kernel axiom check for qwe-eg-lean (QWEEG and Semaev).
#
# Usage: scripts/check_axioms.sh [LEAN_FILE]
#   LEAN_FILE defaults to scripts/Axioms.lean.
#
# Runs `lake env lean LEAN_FILE` and requires:
#   1. Lean itself exits 0 (a missing declaration or an elaboration error fails);
#   2. at least one axiom report per `#print axioms` command in LEAN_FILE
#      (so a file that prints nothing cannot pass vacuously);
#   3. every reported axiom is in the allowlist {propext, Classical.choice, Quot.sound}.
# Exits non-zero otherwise. Used by .github/workflows/ci.yml for both the
# real check and the negative self-test (scripts/test_axiom_check.sh).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"

src=${1:-scripts/Axioms.lean}
if [ ! -f "$src" ]; then
  echo "axiom check: no such file: $src"
  exit 1
fi

out=$(mktemp)
trap 'rm -f "$out"' EXIT

if ! lake env lean "$src" > "$out" 2>&1; then
  cat "$out"
  echo "axiom check failed: `lean $src` exited non-zero"
  exit 1
fi
cat "$out"

reports=$(grep -cE "^'.+' (depends on axioms:|does not depend on any axioms)" "$out" || true)
expected=$(grep -c '^#print axioms' "$src" || true)
if [ "$expected" -eq 0 ]; then
  echo "axiom check failed: $src has no '#print axioms' commands"
  exit 1
fi
if [ "$reports" -lt "$expected" ]; then
  echo "only $reports axiom reports for $expected '#print axioms' commands"
  exit 1
fi
if grep -E "^'.+' depends on axioms:" "$out" \
   | sed -E "s/^'.+' depends on axioms: \[([^]]*)\]$/\1/" \
   | tr ',' '\n' | sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' \
   | grep -v '^$' \
   | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
  echo "nonstandard axioms listed above"
  exit 1
fi
echo "axiom check ok ($reports declarations; only propext, Classical.choice, Quot.sound)"
