import ArakelovHodge.StripSign
import ArakelovHodge.GramBox

/-!
# Bounds with no unknown fibre infimum on the right

The first estimate uses the polynomial correction and a test polynomial.
The second turns an enclosure of a representing function into a mass
residual. Only the second needs a representation hypothesis.
-/

open MeasureTheory Set Polynomial Matrix Module
open FleetWeilCriterion (auto_apply)
namespace WeilF1.Geometry.Plane
noncomputable section

variable {a b : ℝ}

def probe (a b : ℝ) (F : Band) (p : ℝ[X]) :=
  2 * (∫ t, row F t * p.eval t) - ∫ t in Icc a (a+b), (p.eval t)^2

private theorem restrict_row {F : Band} (hf : F ∈ strip a b) (g : ℝ → ℝ) :
    (∫ t in Icc a (a+b), row F t * g t) = ∫ t, row F t * g t :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hf t ht, zero_mul]

theorem probe_le {F : Band} (hf : F ∈ strip a b) (p : ℝ[X]) :
    probe a b F p ≤ mass F := by
  have h := (smooth F).continuous
  have h₁ := (h.mul h).integrableOn_Icc (μ := volume) (a := a) (b := a+b)
  have h₂ := (h.mul p.continuous).integrableOn_Icc (μ := volume) (a := a) (b := a+b)
  have h₃ := (p.continuous.pow 2).integrableOn_Icc (μ := volume) (a := a) (b := a+b)
  have ht : (∫ t in Icc a (a+b), 2 * (row F t * p.eval t)) ≤
      ∫ t in Icc a (a+b), row F t * row F t + (p.eval t)^2 := by
    apply integral_mono (h₂.const_mul _) (h₁.add h₃)
    intro t
    dsimp
    nlinarith only [sq_nonneg (row F t - p.eval t)]
  erw [integral_const_mul, integral_add h₁ h₃, restrict_row hf, restrict_row hf] at ht
  simp only [Pi.pow_apply] at ht
  simp only [probe, mass, auto_apply, sub_zero]
  linarith only [ht]

namespace Cut
variable (c : Cut b) (a : ℝ)

theorem lower_probe (F : ↥(strip a b)) (p : ℝ[X]) (hp : p.natDegree < c.size) :
    probe a b F.val p - polyPair c.poly F.val F.val ≤ c.minimumValue a F := by
  apply (c.fibre_infimum a ((c.read a).rangeRestrict F)).2
  rintro _ ⟨G, he, rfl⟩
  have hm : momentsMap c.size G.val = momentsMap c.size F.val := congrArg Subtype.val he
  have h := corrected_index c.pos c.below c.large G.property
  rw [polyPair_factors hm c.poly (Nat.lt_succ_self _)] at h
  have ht := probe_le G.property p
  unfold probe at ht ⊢
  rw [eval_moments hm p hp] at ht
  linarith only [ht, h]

/-- Unconditional on every bounded strip, including prime returns.
The probe may be chosen separately for each lift. -/
theorem mixed_probe (F : ↥(strip a b)) (p : ℝ[X]) (hp : p.natDegree < c.size)
    {K : Band} (hk : K ∈ high a b c.size) :
    interaction K F.val ^ 2 ≤ defect K *
      (defect F.val + polyPair c.poly F.val F.val - probe a b F.val p) := by
  apply (c.mixed_kernel a F hk).trans
  exact mul_le_mul_of_nonneg_left (by linarith only [c.lower_probe a F p hp])
    ((mass_nonneg K).trans (c.kernel_gap a hk))

/-- On short strips the exterior estimate pays for a positive probe directly. -/
theorem short_lower (hb : b ≤ 1/64) (F : ↥(strip a b))
    (p : ℝ[X]) (hp : p.natDegree < c.size) :
    probe a b F.val p / 8 ≤ c.minimumValue a F := by
  apply (c.fibre_infimum a ((c.read a).rangeRestrict F)).2
  rintro _ ⟨G, he, rfl⟩
  have hm : momentsMap c.size G.val = momentsMap c.size F.val := congrArg Subtype.val he
  have ht := probe_le G.property p
  unfold probe at ht ⊢
  rw [eval_moments hm p hp] at ht
  linarith only [ht, strip_gap hb G.property]

/-- The polynomial may be large. Only the remainder costs residual. -/
theorem mixed_uniform (F : Band) (g : ℝ → ℝ) (hg : Continuous g)
    (rep : ∀ K ∈ high a b c.size, interaction K F = ∫ t, row K t * g t)
    (p : ℝ[X]) (hp : p.natDegree < c.size) {ε : ℝ}
    (he : ∀ t ∈ Icc a (a+b), |g t - p.eval t| ≤ ε)
    {K : Band} (hk : K ∈ high a b c.size) :
    interaction K F ^ 2 ≤ mass K * (b * ε^2) := by
  have hz := eval_moments ((LinearMap.mem_ker.mp hk.2).trans
    (map_zero (momentsMap c.size)).symm) p hp
  simp only [map_zero, Pi.zero_apply, zero_mul, integral_zero] at hz
  have hf := (smooth K).continuous
  have hi := (hf.mul hf).integrableOn_Icc (μ := volume) (a := a) (b := a+b)
  have hj := (hf.mul hg).integrableOn_Icc (μ := volume) (a := a) (b := a+b)
  have hl := (hf.mul p.continuous).integrableOn_Icc (μ := volume) (a := a) (b := a+b)
  have hm : IntegrableOn (fun _ : ℝ => ε^2) (Icc a (a+b)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have key (s : ℝ) : 0 ≤ mass K * (s*s) + 2 * interaction K F * s + b * ε^2 := by
    have h : 0 ≤ ∫ t in Icc a (a+b), (s*s) * (row K t * row K t) +
        (2*s) * (row K t * g t - row K t * p.eval t) + ε^2 := by
      apply setIntegral_nonneg measurableSet_Icc
      intro t ht
      have hu := pow_le_pow_left₀ (abs_nonneg _) (he t ht) 2
      rw [sq_abs] at hu
      nlinarith only [hu, sq_nonneg (s * row K t + (g t - p.eval t))]
    erw [integral_add ((hi.const_mul _).add ((hj.sub hl).const_mul _)) hm,
      integral_add (hi.const_mul _) ((hj.sub hl).const_mul _), integral_const_mul,
      integral_const_mul, integral_sub hj hl, restrict_row hk.1, restrict_row hk.1,
      restrict_row hk.1, hz, setIntegral_const, Real.volume_real_Icc_of_le
        (show a ≤ a+b from le_add_of_nonneg_right c.pos.le), smul_eq_mul] at h
    rw [rep K hk]
    simp only [mass, auto_apply, sub_zero]
    linarith only [h]
  have ht := discrim_le_zero key
  unfold discrim at ht
  linarith only [ht]

/-- Enclose the residual-subtracted form, in the same basis as the
matrix in the original certificate. -/
theorem certify_box
    (L : c.Space a →ₗ[ℝ] ↥(strip a b))
    (hl : ∀ y, (c.read a).rangeRestrict (L y) = y)
    (R : QuadraticForm ℝ (c.Space a)) (hr : ∀ y, 0 ≤ R y)
    (hres : ∀ y, ∀ K ∈ high a b c.size, interaction K (L y).val ^ 2 ≤ mass K * R y)
    {m : ℕ} {A E : GramBox.Mat (finrank ℝ (c.Space a))}
    {B : Matrix (Fin m) (Fin (finrank ℝ (c.Space a))) ℚ}
    {d : Fin (finrank ℝ (c.Space a)) → ℚ}
    (hc : GramBox.check A E B d = true)
    (he : GramBox.Encloses A E (QuadraticForm.toMatrix
      (Module.finBasis ℝ (c.Space a)) ((c.reduction a).q.comp L - R))) :
    (c.matrix a).PosSemidef :=
  c.certify a L hl R hr hres (GramBox.sound hc
    (Matrix.isHermitian_iff_isSymm.mpr (QuadraticForm.isSymm_toMatrix _ _)) he)

end Cut
end
end WeilF1.Geometry.Plane
