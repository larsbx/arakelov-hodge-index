import ArakelovHodge.FirstReturnArithmetic

/-!
# Schur comparison with a joint residual

The two rational boxes control the parity components of the adjusted
low-moment form. The high-moment gap converts the square norm of the
combined response to an allowance in the low-moment form.
-/

open Matrix

namespace WeilF1.FirstReturnArithmetic

/-- Completion of the square for a gap times the high-mode mass. -/
theorem joint_lower {α m cross cost low high : ℝ} (hα : 0 < α) (hm : 0 ≤ m)
    (hcost : 0 ≤ cost) (hhigh : α * m ≤ high) (hcross : cross ^ 2 ≤ m * cost) :
    low - cost / α ≤ low + 2 * cross + high := by
  suffices hs : 0 ≤ α * m + 2 * cross + cost / α by linarith
  by_cases hz : m = 0
  · rw [hz, zero_mul] at hcross
    have hc : cross = 0 := sq_eq_zero_iff.mp (le_antisymm hcross (sq_nonneg _))
    rw [hz, hc]
    positivity
  · have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    have hmain : 0 ≤ m * (α ^ 2 * m + 2 * α * cross + cost) := by
      nlinarith only [sq_nonneg (α * m + cross), hcross]
    have hplain := nonneg_of_mul_nonneg_right (by rwa [mul_comm] :
      0 ≤ (α ^ 2 * m + 2 * α * cross + cost) * m) hpos
    apply nonneg_of_mul_nonneg_right _ hα
    have he : cost / α * α = cost := div_mul_cancel₀ _ hα.ne'
    calc
      0 ≤ α ^ 2 * m + 2 * α * cross + cost := hplain
      _ = (α * m + 2 * cross + cost / α) * α := by
        rw [add_mul, add_mul, he]
        ring

theorem even_of_enclosure {M : Matrix (Fin 17) (Fin 17) ℝ}
    (hM : M.IsHermitian) (h : GramBox.Encloses Even.center Even.radii M) :
    M.PosSemidef := GramBox.sound Even.replay hM h

theorem odd_of_enclosure {M : Matrix (Fin 16) (Fin 16) ℝ}
    (hM : M.IsHermitian) (h : GramBox.Encloses Odd.center Odd.radii M) :
    M.PosSemidef := GramBox.sound Odd.replay hM h

/-- The parity enclosures certify a comparison once the joint
residual term has been charged to the low-moment form. -/
theorem comparison_nonneg {α m cross cost low high : ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hc : 0 ≤ cost)
    (hhigh : α * m ≤ high) (hcross : cross ^ 2 ≤ m * cost)
    {E : Matrix (Fin 17) (Fin 17) ℝ} {O : Matrix (Fin 16) (Fin 16) ℝ}
    (hE : E.IsHermitian) (hO : O.IsHermitian) (he : GramBox.Encloses Even.center Even.radii E)
    (ho : GramBox.Encloses Odd.center Odd.radii O) (x : Fin 17 → ℝ) (y : Fin 16 → ℝ)
    (hform : low - cost / α = star x ⬝ᵥ (E *ᵥ x) + star y ⬝ᵥ (O *ᵥ y)) :
    0 ≤ low + 2 * cross + high := by
  have hleft := (even_of_enclosure hE he).dotProduct_mulVec_nonneg x
  have hright := (odd_of_enclosure hO ho).dotProduct_mulVec_nonneg y
  have hlow : 0 ≤ low - cost / α := by rw [hform]; exact add_nonneg hleft hright
  exact hlow.trans (joint_lower hα hm hc hhigh hcross)

end WeilF1.FirstReturnArithmetic
