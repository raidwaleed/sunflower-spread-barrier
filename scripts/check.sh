#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
LEAN_ONLY=0

for arg in "$@"; do
  case "$arg" in
    --lean-only) LEAN_ONLY=1 ;;
    *)
      echo "Unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

echo "=== [1/4] Building Lean 4 library (warningAsError = true, autoImplicit = false) ==="
(cd "$LEAN_DIR" && lake build)

echo "=== [2/4] Auditing for forbidden tokens (sorry/admit/axiom/native_decide/unsafe/implemented_by) ==="
if grep -rnE "\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b" \
    "$LEAN_DIR/SunflowerSpread.lean" "$LEAN_DIR/SunflowerSpread/"; then
  echo "ERROR: Forbidden token found in Lean sources!" >&2
  exit 1
else
  echo "CLEAN: zero forbidden tokens."
fi

echo "=== [3/4] Auditing #print axioms on all 15 main theorems ==="
AXIOM_OUT="$(cd "$LEAN_DIR" && lake env lean --stdin <<'EOF'
import SunflowerSpread

#print axioms SunflowerSpread.not_isSpreadDist_of_dual_cover
#print axioms SunflowerSpread.G_family_uniform
#print axioms SunflowerSpread.G_family_noDisjoint
#print axioms SunflowerSpread.G_family_uniformSpread
#print axioms SunflowerSpread.G_intersecting_spread
#print axioms SunflowerSpread.exists_intersecting_spread_gt
#print axioms SunflowerSpread.shifted_noDisjoint_witness
#print axioms SunflowerSpread.shifted_noDisjoint_not_spread_2er
#print axioms SunflowerSpread.shifted_intersecting_not_spread_five
#print axioms SunflowerSpread.shifted_intersecting_not_spread_nine_halves
#print axioms SunflowerSpread.rWiseIntersecting_spread_pow_le
#print axioms SunflowerSpread.rp2Family_uniform
#print axioms SunflowerSpread.rp2Family_intersecting
#print axioms SunflowerSpread.rp2Family_uniformSpread_two
#print axioms SunflowerSpread.padding_step_preserves_spread_and_noDisjoint
EOF
)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
# Collapse line breaks inside [...] blocks
blocks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
assert len(blocks) == 15, f"Expected 15 audited theorems, found {len(blocks)}"
for name, ax_str in blocks:
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    extra = axs - allowed
    assert not extra, f"Non-standard axioms in {name}: {extra}"
print(f"AXIOM AUDIT PASSED: all {len(blocks)} theorems use only {sorted(allowed)}.")
PY

if [ "$LEAN_ONLY" -eq 1 ]; then
  echo "=== [4/4] Skipping Python LP checks (--lean-only) ==="
  exit 0
fi

echo "=== [4/4] Running quick Python LP & numerical verification checks ==="
if python3 -c "import numpy, scipy" 2>/dev/null; then
  (cd "$ROOT_DIR" && python3 verify_additive_bounds.py)
  (cd "$ROOT_DIR" && python3 verify_rwise_and_subsampling.py)
  echo "PYTHON CHECKS PASSED."
else
  echo "WARNING: numpy/scipy not installed; skipping Python LP verification." >&2
fi
