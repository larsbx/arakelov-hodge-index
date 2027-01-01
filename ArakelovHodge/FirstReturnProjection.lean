import ArakelovHodge.FirstReturnSchur
import ArakelovHodge.FirstReturnDefect

/-!
# Joint residuals of the logarithmic comparison

The residual has jumps at the two rational edges. The integral argument
requires square integrability, with no continuity assumption on that row.
-/

open MeasureTheory Set Matrix
namespace WeilF1.LogarithmicMoments
noncomputable section

def pairing (f g : ℝ → ℝ) := ∫ t in Icc 0 width, f t * g t

theorem joint_cs {u r : ℝ → ℝ}
    (hu : IntegrableOn (fun t => u t ^ 2) (Icc 0 width))
    (hr : IntegrableOn (fun t => r t ^ 2) (Icc 0 width))
    (hur : IntegrableOn (fun t => u t * r t) (Icc 0 width)) :
    pairing u r ^ 2 ≤ mass u * mass r := by
  have h (s : ℝ) : 0 ≤ mass u * (s*s) + 2 * pairing u r * s + mass r := by
    have hi : 0 ≤ ∫ t in Icc 0 width,
        (s*s) * u t ^ 2 + (2*s) * (u t * r t) + r t ^ 2 := by
      apply setIntegral_nonneg measurableSet_Icc
      intro t _
      nlinarith only [sq_nonneg (s*u t + r t)]
    erw [integral_add ((hu.const_mul _).add (hur.const_mul _)) hr,
      integral_add (hu.const_mul _) (hur.const_mul _),
      integral_const_mul, integral_const_mul] at hi
    unfold mass pairing
    linarith only [hi]
  have ht := discrim_le_zero h
  unfold discrim at ht
  linarith only [ht]

open FirstReturnArithmetic

/-- Use a residual measured in physical coordinates. The high row
can be a difference with a polynomial and need not be a compact band. -/
theorem schur_transfer {f u r : ℝ → ℝ} {L low : ℝ}
    (hu : Continuous u)
    (hL : ∀ t ∈ Icc 0 width, ∀ s ∈ Icc 0 width, |u t-u s| ≤ L*|t-s|)
    (hm : ∀ k < 33, (∫ t in Icc 0 width, u t * t ^ k) = 0)
    (hr : IntegrableOn (fun t => r t ^ 2) (Icc 0 width))
    (hur : IntegrableOn (fun t => u t * r t) (Icc 0 width))
    (hexpand : comparison f = low + 2 * pairing u r + comparison u)
    {E : Matrix (Fin 17) (Fin 17) ℝ} {O : Matrix (Fin 16) (Fin 16) ℝ}
    (hE : E.IsSymm) (hO : O.IsSymm)
    (he : GramBox.Encloses Even.center Even.radii E)
    (ho : GramBox.Encloses Odd.center Odd.radii O)
    (x : Fin 17 → ℝ) (y : Fin 16 → ℝ)
    (hform : low - 10 * mass r = x ⬝ᵥ (E *ᵥ x) + y ⬝ᵥ (O *ᵥ y)) :
    0 ≤ comparison f := by
  rw [hexpand]
  exact comparison_nonneg (by norm_num : (0:ℝ) < 1/10) (mass_nonneg u)
    (mass_nonneg r) (high_gap hu hL hm)
    (joint_cs (hu.pow 2).integrableOn_Icc hr hur)
    (Matrix.isHermitian_iff_isSymm.mpr hE) (Matrix.isHermitian_iff_isSymm.mpr hO)
    he ho x y (by rw [star_trivial, star_trivial, ← hform]; ring)

end
end WeilF1.LogarithmicMoments
