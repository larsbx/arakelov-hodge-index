#!/usr/bin/env bash
# Positive: library builds, axioms are standard, no sorry. Negative: every mutant must fail.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build >/dev/null || { echo "FAIL build"; exit 1; }
out=$(lake env lean test/Axioms.lean 2>&1)
if echo "$out" | grep -Eq 'sorryAx|(^|[[:space:]])error:'; then echo "FAIL axioms"; echo "$out"; exit 1; fi
if echo "$out" | grep "depends on axioms" | grep -vq "\[propext, Classical.choice, Quot.sound\]"; then
  echo "FAIL non-standard axioms"; echo "$out"; exit 1; fi
echo "ok   axioms: only propext/choice/Quot.sound"
if grep -rn "sorry\|native_decide\|^axiom" ArakelovHodge ArakelovHodge.lean; then echo "FAIL sorry/axiom"; exit 1; fi
echo "ok   no sorry"
lake env lean test/Geometry.lean
echo "ok   N6 geometric controls"
lake env lean test/Concentration.lean
echo "ok   N6 concentration and finite diagonal"
lake env lean test/Diagonal.lean
echo "ok   N6 cutoff, tangential coefficients and descent"
lake env lean test/Germ.lean
echo "ok   N6 tangential germ, contact calibration and quotient descent"
lake env lean test/Plane.lean
echo "ok   N6 translation surface, orbit restrictions and mixed intersections"
lake env lean test/Sections.lean
echo "ok   N6 ruling sections, support gaps and positive returns"
lake env lean test/Moments.lean
echo "ok   N6 moment reduction, mixed bounds and indefinite lift control"
lake env lean test/StripCertificates.lean
echo "ok   N6 strip positivity, Gram enclosures and rejection controls"
lake env lean test/FirstReturn.lean
echo "ok   N6 moment Gram and prime-return controls"
python3 benchmarks/first-return.py | diff -u benchmarks/first-return.csv -
echo "ok   first-return certificate selection replay"
lake env lean test/FullStripCertificate.lean
echo "ok   full-response and spanning controls"
python3 benchmarks/first-return-rational.py --lean | diff -u ArakelovHodge/FirstReturnArithmetic.lean -
echo "ok   33-moment logarithmic comparison arithmetic replay"
python3 benchmarks/first-return-identification.py
for f in test/mutants/*.lean; do
  if lake env lean "$f" >/dev/null 2>&1; then echo "FAIL mutant accepted: $f"; exit 1; else echo "ok   mutant rejected: $(basename "$f")"; fi
done
