import ArakelovHodge.ResidualBounds

/-!
# Strict positivity survives the infimum on a short strip

A positive value at every nonzero representative would not suffice.
One nonzero moment forces a common positive bound on its entire fibre.
-/

open Polynomial MeasureTheory Set Matrix Module
namespace WeilF1.Geometry.Plane.Cut
noncomputable section

variable {b : ℝ} (c : Cut b) (a : ℝ)

theorem short_moment (hb : b ≤ 1/64) (F : ↥(strip a b)) (i : Fin c.size) :
    (c.read a F i)^2 ≤ (∫ t in Icc a (a+b), (t^i.val)^2) * (8 * c.minimumValue a F) := by
  have h (s : ℝ) : 0 ≤ (∫ t in Icc a (a+b), (t^i.val)^2) * (s*s) +
      (-2 * c.read a F i) * s + 8 * c.minimumValue a F := by
    have hd : (C s * X^i.val).natDegree < c.size := by
      exact lt_of_le_of_lt (natDegree_mul_le.trans (by simp)) i.isLt
    have ht := c.short_lower a hb F _ hd
    unfold probe at ht
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow,
      show ∀ t : ℝ, row F.val t * (s * t^i.val) = s * (row F.val t * t^i.val)
        from fun _ => by ring, integral_const_mul] at ht
    change 0 ≤ _ * (s*s) + (-2 * (∫ t, row F.val t * t^i.val)) * s + _
    linarith only [ht]
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith only [hh]

theorem short_posDef (hb : b ≤ 1/64) : (c.matrix a).PosDef := by
  let e := Module.finBasis ℝ (c.Space a)
  let Q := (c.reduction a).reduced
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(c.short_psd a hb).isHermitian, ?_⟩
  intro x hx
  have he : star x ⬝ᵥ ((c.matrix a) *ᵥ x) = Q (e.equivFun.symm x) := by
    rw [star_trivial]
    exact (dotProduct_toMatrix₂_mulVec e e Q.associated x x).trans
      (Q.associated_eq_self_apply ℝ _)
  rw [he]
  obtain ⟨F,hF⟩ := (c.read a).surjective_rangeRestrict (e.equivFun.symm x)
  rw [← hF]
  change 0 < c.minimumValue a F
  by_contra! hn
  have hz : (c.read a).rangeRestrict F = 0 := by
    apply Subtype.ext
    funext i
    have h := c.short_moment a hb F i
    have ht : 0 ≤ ∫ t in Icc a (a+b), (t^i.val)^2 := integral_nonneg fun _ => sq_nonneg _
    change c.read a F i = 0
    exact sq_eq_zero_iff.mp (le_antisymm
      (h.trans (mul_nonpos_of_nonneg_of_nonpos ht (by linarith))) (sq_nonneg _))
  exact hx (e.equivFun.symm.injective (by rw [← hF, hz, map_zero]))

end
end WeilF1.Geometry.Plane.Cut
