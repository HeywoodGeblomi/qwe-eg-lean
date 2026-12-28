#!/usr/bin/env bash
# Self-test for the full audit: unlisted private declarations must be checked,
# and modules missing from the imported roots must fail.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fails=0

cat > "$tmp/AuditClean.lean" <<'EOF'
module
public theorem audit_clean : True := trivial
private theorem audit_private_clean : 1 = 1 := rfl
EOF

cat > "$tmp/AuditSorry.lean" <<'EOF'
module
public theorem audit_public : True := trivial
private theorem audit_private_sorry : True := sorry
EOF

cat > "$tmp/AuditAxiom.lean" <<'EOF'
module
private axiom AuditBadAxiom : True
EOF

cat > "$tmp/AuditNative.lean" <<'EOF'
module
private theorem audit_private_native : (List.range 50).length = 50 := by native_decide
EOF

cat > "$tmp/AuditOrphan.lean" <<'EOF'
theorem audit_orphan : True := trivial
EOF

for m in AuditClean AuditSorry AuditAxiom AuditNative AuditOrphan; do
  lake env lean -R "$tmp" "$tmp/$m.lean" -o "$tmp/$m.olean"
done
base_path=$(lake env printenv LEAN_PATH)

run_audit() {
  LEAN_PATH="$tmp:$base_path" lake env lean --run scripts/AuditAll.lean "$@"
}

if run_audit AuditClean -- AuditClean > "$tmp/log" 2>&1; then
  echo "full audit self-test ok: clean module passed"
else
  cat "$tmp/log"
  echo "full audit self-test FAILED: clean module"
  fails=$((fails + 1))
fi

expect_fail() {
  local label=$1 needle=$2
  shift 2
  local rc=0
  run_audit "$@" > "$tmp/log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] && grep -qF -- "$needle" "$tmp/log"; then
    echo "full audit self-test ok: $label rejected"
  else
    cat "$tmp/log"
    echo "full audit self-test FAILED: $label (exit $rc)"
    fails=$((fails + 1))
  fi
}

expect_fail "private sorry" "sorryAx" AuditSorry -- AuditSorry
expect_fail "private custom axiom" "AuditBadAxiom" AuditAxiom -- AuditAxiom
expect_fail "private native_decide" "depends on nonstandard axioms" AuditNative -- AuditNative
expect_fail "unimported module" "is not imported by the default targets" AuditClean -- AuditClean AuditOrphan
expect_fail "empty input" "no modules specified"

if [ "$fails" -ne 0 ]; then
  exit 1
fi
echo "full audit self-test ok (1 positive, 5 negative cases)"
