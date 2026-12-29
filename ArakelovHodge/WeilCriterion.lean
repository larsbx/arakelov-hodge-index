module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Weil criterion in logarithmic coordinates

Use logarithmic coordinates `t = log x` on the positive multiplicative reals.
The test class and local terms are those of Connes, *The Riemann Hypothesis:
Past, Present and a Letter Through Time*, §4.1, (10)–(11). `W` is minus the
real part of the local sum. See `docs/weil-criterion.md` for the normalization
and the boundary of the Lean proof.
-/

open MeasureTheory
open scoped ContDiff

@[expose] public section

namespace ArakelovHodge.Weil

/-- The transform at `i * a` in log coordinates and the `x^(-i s)` convention. -/
noncomputable def mellinMoment (a : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, f t * (Real.exp (a * t) : ℂ)

/-- Complex smooth compactly supported functions with both pole terms killed. -/
structure WeilTest where
  toFun : ℝ → ℂ
  smooth : ContDiff ℝ ∞ toFun
  compactSupport : HasCompactSupport toFun
  moment_pos : mellinMoment (1 / 2) toFun = 0
  moment_neg : mellinMoment (-1 / 2) toFun = 0

/-- `f ⋆ g*` in log coordinates, with `g*(t) = conj (g(-t))`. -/
noncomputable def correlation (f g : WeilTest) (t : ℝ) : ℂ :=
  ∫ u : ℝ, f.toFun (t + u) * star (g.toFun u)

/-- Finite-place contribution at `p`, with the sum starting at prime power `p¹`. -/
noncomputable def primeTerm (h : ℝ → ℝ) (p : Nat.Primes) : ℝ :=
  let logp := Real.log (p.val : ℝ)
  logp * ∑' n : ℕ,
    let t := ((n + 1 : ℕ) : ℝ) * logp
    Real.exp (-t / 2) * (h t + h (-t))

/-- Real-place contribution with the subtraction at `t = 0` inside the integral. -/
noncomputable def realTerm (h : ℝ → ℝ) : ℝ :=
  (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) * h 0 +
    ∫ t in Set.Ioi (0 : ℝ),
      (h t + h (-t) - 2 * Real.exp (-t / 2) * h 0) *
        (Real.exp (t / 2) / (Real.exp t - Real.exp (-t)))

/-- Weil's explicit-formula functional in the positivity sign convention,
realified for a real intersection form. -/
noncomputable def W (h : ℝ → ℂ) : ℝ :=
  let hRe := fun t => (h t).re
  let primeSum := ∑' p : Nat.Primes, primeTerm hRe p
  Neg.neg (realTerm hRe + primeSum)

/-- Classical analytic input, to be supplied as a hypothesis. -/
def WeilCriterion : Prop :=
  RiemannHypothesis ↔ ∀ f : WeilTest, 0 ≤ W (correlation f f)

end ArakelovHodge.Weil
