import ArakelovHodge.MomentMatrix

/-!
# Exact residual and a sufficient lower certificate

Lifting a finite moment vector bounds its reduced value from above.
Bound the mixed terms against the moment kernel to certify the other side.
-/

open Matrix Module
namespace WeilF1.Geometry.Plane.Cut
noncomputable section

variable {b : ℝ} (c : Cut b) (a : ℝ)

def minimumValue (F : ↥(strip a b)) :=
  (c.reduction a).reduced ((c.read a).rangeRestrict F)

theorem upper (F : ↥(strip a b)) : c.minimumValue a F ≤ defect F.val :=
  (c.reduction a).lower (v := F) rfl

theorem kernel_gap {K : Band} (hk : K ∈ high a b c.size) : mass K ≤ defect K := by
  have h := corrected_index c.pos c.below c.large (a := a) (F := K) hk.1
  rw [polyPair_vanish (LinearMap.mem_ker.mp hk.2) c.poly (Nat.lt_succ_self _), add_zero] at h
  exact h

/-- A mixed bound with no assumption on the other band or its sign. -/
theorem mixed_kernel (F : ↥(strip a b)) {K : Band} (hk : K ∈ high a b c.size) :
    interaction K F.val ^ 2 ≤ defect K * (defect F.val - c.minimumValue a F) := by
  have hh (t : ℝ) :
      0 ≤ defect K * (t*t) + 2 * interaction K F.val * t +
        (defect F.val - c.minimumValue a F) := by
    let U : ↥(strip a b) := ⟨t • K + F.val,
      (strip a b).add_mem ((strip a b).smul_mem t hk.1) F.property⟩
    have he : (c.read a).rangeRestrict U = (c.read a).rangeRestrict F := by
      apply Subtype.ext
      change momentsMap c.size (t • K + F.val) = momentsMap c.size F.val
      rw [map_add, map_smul, LinearMap.mem_ker.mp hk.2, smul_zero, zero_add]
    have hl : c.minimumValue a F ≤ defect U.val := (c.fibre_infimum a ((c.read a).rangeRestrict F)).1
      ⟨U, he, rfl⟩
    change c.minimumValue a F ≤ defect (t • K + F.val) at hl
    rw [quadratic] at hl
    linarith only [hl]
  have h := discrim_le_zero hh
  unfold discrim at h
  linarith only [h]

/-- Exact lower-bound test. This includes the zero residual and null cases. -/
theorem residual_iff (F : ↥(strip a b)) {r : ℝ} (hr : 0 ≤ r) :
    defect F.val - r ≤ c.minimumValue a F ↔
      ∀ K ∈ high a b c.size, interaction K F.val ^ 2 ≤ defect K * r := by
  constructor
  · intro h K hk
    exact (c.mixed_kernel a F hk).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h]) ((mass_nonneg K).trans (c.kernel_gap a hk)))
  intro h
  apply (c.fibre_infimum a ((c.read a).rangeRestrict F)).2
  rintro _ ⟨G,he,rfl⟩
  let K := G.val - F.val
  have hk : K ∈ high a b c.size := by
    refine ⟨(strip a b).sub_mem G.property F.property, LinearMap.mem_ker.mpr ?_⟩
    have hh : momentsMap c.size G.val = momentsMap c.size F.val := congrArg Subtype.val he
    rw [show K = G.val - F.val from rfl, map_sub, hh, sub_self]
  have hn := (mass_nonneg K).trans (c.kernel_gap a hk)
  have heq := quadratic K F.val 1
  rw [one_smul, show K + F.val = G.val from sub_add_cancel _ _] at heq
  by_contra! hbad
  have ht : defect K + 2 * interaction K F.val + r < 0 := by linarith only [heq, hbad]
  have hu : 2 * interaction K F.val - (defect K + r) < 0 := by linarith only [ht, hn, hr]
  nlinarith only [h K hk, sq_nonneg (defect K - r), mul_pos_of_neg_of_neg ht hu]

/-- A linear lift and an upper bound on its residual supply a finite
matrix test. The mass bound on the kernel is independent of the result. -/
theorem certify
    (L : c.Space a →ₗ[ℝ] ↥(strip a b))
    (hl : ∀ y, (c.read a).rangeRestrict (L y) = y)
    (R : QuadraticForm ℝ (c.Space a)) (hr : ∀ y, 0 ≤ R y)
    (hres : ∀ y, ∀ K ∈ high a b c.size, interaction K (L y).val ^ 2 ≤ mass K * R y)
    (hm : (QuadraticForm.toMatrix
      (Module.finBasis ℝ (c.Space a)) ((c.reduction a).q.comp L - R)).PosSemidef) :
    (c.matrix a).PosSemidef := by
  rw [matrix, matrix_iff]
  rw [matrix_iff] at hm
  intro y
  have ht := (c.residual_iff a (L y) (hr y)).mpr (fun K hk =>
    (hres y K hk).trans (mul_le_mul_of_nonneg_right (c.kernel_gap a hk) (hr y)))
  rw [minimumValue, hl] at ht
  exact (show 0 ≤ defect (L y).val - R y from hm y).trans ht

end
end WeilF1.Geometry.Plane.Cut
