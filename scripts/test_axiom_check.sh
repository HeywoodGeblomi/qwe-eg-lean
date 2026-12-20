#!/usr/bin/env bash
# Negative self-test for scripts/check_axioms.sh.
#
# Proves the CI axiom check is not vacuously passing: temporary scratch files
# (written outside the repo, under `mktemp -d`) that use `sorry`, a custom
# `axiom`, or `native_decide` must make the checker exit non-zero *because of
# the disallowed axiom*, while a clean scratch file must pass. Also checks that
# a file with no `#print axioms` and a file naming a missing declaration fail.
# Scratch files import nothing, so this needs only the toolchain, not a build.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
check=scripts/check_axioms.sh

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fails=0

cat > "$tmp/Clean.lean" <<'EOF'
theorem clean_ok : True := trivial
#print axioms clean_ok
EOF

cat > "$tmp/Sorry.lean" <<'EOF'
theorem bad_sorry : True := sorry
#print axioms bad_sorry
EOF

cat > "$tmp/CustomAxiom.lean" <<'EOF'
axiom BadAxiom.bad : True
theorem bad_custom : True := BadAxiom.bad
#print axioms bad_custom
EOF

cat > "$tmp/NativeDecide.lean" <<'EOF'
theorem bad_native : (List.range 50).length = 50 := by native_decide
#print axioms bad_native
EOF

cat > "$tmp/NoPrint.lean" <<'EOF'
theorem quiet : True := sorry
EOF

cat > "$tmp/Missing.lean" <<'EOF'
#print axioms NoSuch.declaration_xyz
EOF

# expect_pass LABEL FILE
expect_pass() {
  local label=$1 file=$2 rc=0
  bash "$check" "$file" > "$tmp/log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "self-test ok: $label passed (exit 0)"
  else
    echo "self-test FAILED: $label should pass but exited $rc"
    cat "$tmp/log"
    fails=$((fails + 1))
  fi
}

# expect_fail LABEL FILE NEEDLE
# NEEDLE must appear in the checker output, so the failure is for the right reason.
expect_fail() {
  local label=$1 file=$2 needle=$3 rc=0
  bash "$check" "$file" > "$tmp/log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "self-test FAILED: $label was accepted (exit 0)"
    cat "$tmp/log"
    fails=$((fails + 1))
  elif grep -qF -- "$needle" "$tmp/log"; then
    echo "self-test ok: $label rejected (exit $rc)"
  else
    echo "self-test FAILED: $label exited $rc but not with '$needle'"
    cat "$tmp/log"
    fails=$((fails + 1))
  fi
}

expect_pass "clean scratch file"            "$tmp/Clean.lean"
expect_fail "sorry (sorryAx)"               "$tmp/Sorry.lean"        "sorryAx"
expect_fail "custom axiom"                  "$tmp/CustomAxiom.lean"  "BadAxiom.bad"
expect_fail "native_decide"                 "$tmp/NativeDecide.lean" "nonstandard axioms listed above"
expect_fail "no '#print axioms' commands"   "$tmp/NoPrint.lean"      "no '#print axioms' commands"
expect_fail "missing declaration"           "$tmp/Missing.lean"      "exited non-zero"

if [ "$fails" -ne 0 ]; then
  echo "axiom check self-test: $fails case(s) failed"
  exit 1
fi
echo "axiom check self-test ok (1 positive, 5 negative cases)"
