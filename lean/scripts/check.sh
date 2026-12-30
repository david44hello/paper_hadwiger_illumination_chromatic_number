#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Source scan for forbidden tokens and custom axioms ==="
if grep -rnwE 'sorry|admit|native_decide|implemented_by|extern|unsafe|csimp|debug\.skipKernelTC' --include='*.lean' HadwigerChromatic.lean HadwigerChromatic/ PrintAxioms.lean; then
  echo "FAIL: forbidden token found in Lean source"
  exit 1
fi
if grep -rnE '^[[:space:]]*((public|private|protected|noncomputable)[[:space:]]+)*axiom[[:space:]]' --include='*.lean' HadwigerChromatic.lean HadwigerChromatic/ PrintAxioms.lean; then
  echo "FAIL: custom axiom declaration found in Lean source"
  exit 1
fi
echo "PASS: source scan clean"

echo "=== 2. Building Lean library ==="
lake build

echo "=== 3. Checking types and axioms of all 10 proved main theorems ==="
OUT="$(mktemp)"
trap 'rm -f "$OUT"' EXIT
lake env lean PrintAxioms.lean | tee "$OUT"

EXPECTED=(
  HadwigerChromatic.Paper.thm_main_planar
  HadwigerChromatic.Paper.thm_circumference
  HadwigerChromatic.Paper.thm_orthant_width
  HadwigerChromatic.Paper.thm_sixty
  HadwigerChromatic.Paper.thm_measure
  HadwigerChromatic.Paper.thm_chromatic
  HadwigerChromatic.Paper.thm_closed_cap
  HadwigerChromatic.Paper.thm_eight_colors
  HadwigerChromatic.Paper.thm_quadratic
  HadwigerChromatic.Paper.thm_matching
)

python3 - "$OUT" "${EXPECTED[@]}" <<'PY'
import re, sys

text = open(sys.argv[1], encoding="utf-8").read()
expected = sys.argv[2:]
allowed = {"propext", "Classical.choice", "Quot.sound"}

blocks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S)
found = {}
for name, ax_str in blocks:
    axioms = {tok.strip() for tok in ax_str.replace("\n", " ").split(",") if tok.strip()}
    found[name] = axioms

missing = [name for name in expected if name not in found]
if missing:
    print("FAIL: missing axiom reports for:", missing)
    sys.exit(1)

bad = {}
for name in expected:
    extra = found[name] - allowed
    if extra:
        bad[name] = sorted(extra)
if bad:
    print("FAIL: non-standard axioms detected:", bad)
    sys.exit(1)

print(f"Verified {len(expected)} proved main theorems: all depend only on standard axioms.")
PY

echo "PASS: Build, source scan, and axiom check for all 10 proved main theorems."
