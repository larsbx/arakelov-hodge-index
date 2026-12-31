import ArakelovHodge.TranslationComparison
import ArakelovHodge.ShortSupport
import ArakelovHodge.CorrelationEnergy

/-!
# An index estimate on arbitrary translates of short strips

The ruling degrees need not vanish or have the same sign. The product
of the two moments is a single exponential moment of the overlap.
-/

open Real MeasureTheory Set
open FleetWeilCriterion (auto auto_apply ft_auto ft_neg_half_I ft_half_I)
namespace WeilF1.Geometry.Plane
noncomputable section

def mass (F : Band) := auto (row F) 0

theorem mass_nonneg (F : Band) : 0 ≤ mass F := by
  simp only [mass, auto_apply, sub_zero]
  exact integral_nonneg fun _ => mul_self_nonneg _

theorem moment_product (F : Band) :
    forward F * backward F = ∫ x, auto (row F) x * exp (x / 2) := by
  obtain ⟨R, hR⟩ := exists_bound (compact F)
  have he := ft_auto (smooth F).continuous hR (-(Complex.I / 2))
  rw [neg_neg, ft_neg_half_I, ft_neg_half_I, ft_half_I] at he
  have hf : forward F = ∫ x, row F x * exp (x / 2) := by
    change (∫ x, row F x * (exp (-x/2) * exp x)) = _
    simp_rw [← exp_add, show ∀ x : ℝ, -x/2+x = x/2 from fun x => by ring]
  rw [hf]
  change (∫ x, row F x * exp (x / 2)) * (∫ x, row F x * exp (-x / 2)) = _
  exact_mod_cast he.symm

theorem auto_lower (F : Band) (x : ℝ) : -mass F ≤ auto (row F) x := by
  let f := row F
  have hi : Integrable (fun t => f t * f t) :=
    ((smooth F).continuous.mul (smooth F).continuous).integrable_of_hasCompactSupport
      (compact F).mul_right
  have hj := hi.comp_sub_right x
  have hk : Integrable (fun t => f t * f (t - x)) :=
    ((smooth F).continuous.mul ((smooth F).continuous.comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport (compact F).mul_right
  have h : (∫ t, (-2 : ℝ) * (f t * f (t-x))) ≤
      ∫ t, f t * f t + f (t-x) * f (t-x) := by
    apply integral_mono (hk.const_mul _) (hi.add hj)
    intro t
    dsimp
    nlinarith only [sq_nonneg (f t + f (t-x))]
  rw [integral_const_mul, integral_add hi hj,
      integral_sub_right_eq_self (fun t => f t * f t) x] at h
  simp only [mass, auto_apply, sub_zero]
  unfold f at h
  linarith only [h]

/-- The width is the diameter of a containing interval, regardless of its centre. -/
def strip (a R : ℝ) : Submodule ℝ Band where
  carrier := {F | ∀ t, t ∉ Icc a (a+R) → row F t = 0}
  zero_mem' := by simp
  add_mem' {F G} hf hg t ht := by simp [hf t ht, hg t ht]
  smul_mem' c F hf t ht := by simp [hf t ht]

theorem overlap_support {a R : ℝ} {F : Band} (hf : F ∈ strip a R) (x : ℝ)
    (hx : R < |x|) : auto (row F) x = 0 := by
  rw [auto_apply]
  have he : (fun t => row F t * row F (t-x)) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ Icc a (a+R)
    · have hu : t-x ∉ Icc a (a+R) := by
        intro hu
        apply (not_le.mpr hx)
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
      rw [hf _ hu, mul_zero]
    rw [hf _ ht, zero_mul]
  rw [he, integral_zero]

theorem moment_wide {R : ℝ} (hr : 0 < R) (F : Band)
    (hs : ∀ x, R < |x| → auto (row F) x = 0) :
    -(2*R*exp (R/2)) * mass F ≤ forward F * backward F := by
  rw [moment_product]
  let u := fun x => auto (row F) x * exp (x/2)
  have hi : Integrable u :=
    ((composed F F).property.1.continuous.mul (show Continuous (fun x : ℝ => exp (x/2))
      by fun_prop)).integrable_of_hasCompactSupport (composed F F).property.2.mul_right
  have he : (∫ x in Icc (-R) R, u x) = ∫ x, u x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' := lt_of_not_ge (fun h => hx (abs_le.mp h) : ¬ |x| ≤ R)
    simp [u, hs x hx']
  have hh : (∫ _ in Icc (-R) R, -(exp (R/2) * mass F)) ≤ ∫ x in Icc (-R) R, u x := by
    apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      hi.integrableOn measurableSet_Icc
    intro x hx
    have h₁ := mul_le_mul_of_nonneg_right (auto_lower F x) (exp_pos (x/2)).le
    have h₂ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show x/2 ≤ R/2 by linarith [hx.2]))
      (mass_nonneg F)
    dsimp [u]
    linarith only [h₁, h₂]
  rw [he, setIntegral_const, volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul] at hh
  unfold u at hh
  linarith only [hh]

theorem moment_bound {R : ℝ} (hr : 0 < R) (hr1 : R ≤ 1) (F : Band)
    (hs : ∀ x, R < |x| → auto (row F) x = 0) :
    -(6*R) * mass F ≤ forward F * backward F := by
  have h := (exp_le_exp.mpr (show R/2 ≤ 1 by linarith)).trans exp_one_lt_three.le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*R by positivity)) (mass_nonneg F)
  linarith only [he, moment_wide hr F hs]

structure Narrow (R : ℝ) : Prop where
  pos : 0 < R
  small : 24 * R ≤ 1
  noReturn : R < log 2
  tail : ShortSupport.threshold ≤ -log R

theorem narrow_exists : ∃ R : ℝ, Narrow R := by
  let R := min (min (1/24) (log 2 / 2)) (exp (-ShortSupport.threshold))
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < R := by unfold R; positivity
  have h₁ : R ≤ 1/24 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : R ≤ log 2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ := log_le_log hp (show R ≤ exp (-ShortSupport.threshold) from min_le_right _ _)
  rw [log_exp] at h₃
  exact ⟨R, hp, by linarith, by linarith, by linarith⟩

def defect (F : Band) := 2 * forward F * backward F - intersection F F

theorem local_gap {R : ℝ} (hr : Narrow R) (F : Band)
    (hs : ∀ x, R < |x| → auto (row F) x = 0) : mass F / 2 ≤ defect F := by
  have h1 : R ≤ 1 := by linarith [hr.small]
  have hi : intersection F F ≤ -mass F := by
    rw [intersection_eq]
    exact ShortSupport.estimate hr.pos h1 hr.noReturn hr.tail (composed F F).property.1
      (Energy.peak (smooth F).continuous (compact F)) (mass_nonneg F) hs
  unfold defect
  linarith only [hi, moment_bound hr.pos h1 F hs,
    mul_le_mul_of_nonneg_right hr.small (mass_nonneg F)]

theorem strip_index {a R : ℝ} (hr : Narrow R) (F : Band) (hf : F ∈ strip a R) :
    intersection F F ≤ 2 * forward F * backward F := by
  exact sub_nonneg.mp ((div_nonneg (mass_nonneg F) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (local_gap hr F (overlap_support hf)))

end
end WeilF1.Geometry.Plane
