#!/usr/bin/env bash
# Sequential, fresh output. --local uses preinstalled Mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
finish() { rm -rf -- "$tmp"; }
trap finish EXIT
for check in geometry graphs; do
  python3 -B "verification/$check.py" > "$tmp/$check.json"
  diff -u "verification/$check.json" "$tmp/$check.json"
  echo "$check matches"
done
if [[ "${1:-}" == '--python' ]]; then exit 0; fi
(
  cd lean
  export LEAN_NUM_THREADS=1
  lean --version | grep -F 'version 4.33.1,'
  case "${1:-}" in
    --local) : "${LEAN_PATH:?Set LEAN_PATH to pinned dependency paths}" ;;
    '') export LEAN_PATH="$(lake env printenv LEAN_PATH)" ;;
    *) echo "usage: bash verification/replay.sh [--python|--local]" >&2; exit 2 ;;
  esac
  export LEAN_PATH="$tmp:$LEAN_PATH"
  for unit in Rank Cut Threshold Occupancy; do
    lean -j1 -DwarningAsError=true -o "$tmp/$unit.olean" "$unit.lean"
    echo "$unit passed"
  done
  lean -j1 -DwarningAsError=true Probes.lean > "$tmp/axioms.txt"
)
diff -u verification/axioms.txt "$tmp/axioms.txt"
python3 - "$tmp/axioms.txt" <<'PY'
import sys
from pathlib import Path
lines=Path(sys.argv[1]).read_text().splitlines()
if len(lines) != 31 or len(set(lines)) != 31 or not all(
    z.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for z in lines):
    raise SystemExit('unexpected axiom output')
print('31 standard-only reports')
PY
