#!/usr/bin/env bash
# Audit every compiled declaration in QWEEG and Semaev, not just the selected
# declarations listed in scripts/Axioms.lean. Also fail if a tracked library
# source file is not imported by the default targets.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"

mods=()
while IFS= read -r -d '' f; do
  m=${f%.lean}
  mods+=("${m//\//.}")
done < <(git ls-files -z -- QWEEG.lean QWEEG Semaev.lean Semaev)

if [ "${#mods[@]}" -eq 0 ]; then
  echo "full axiom audit failed: no library source files found"
  exit 1
fi
lake env lean --run scripts/AuditAll.lean QWEEG Semaev -- "${mods[@]}"
