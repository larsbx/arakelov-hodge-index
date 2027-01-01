import ArakelovHodge.ExplicitCut

/-!
# A numerical width with no residual hypothesis

Retain the negative Archimedean tail beyond the support, first
against 1/x - 1 and then against 2 exp(-x).
-/

open Real Set MeasureTheory
open FleetWeilCriterion (auto)
namespace WeilF1.Geometry.Plane
noncomputable section

private theorem exterior {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h₁ : u x = 0)
    (h₂ : u (-x) = 0) (hu : 0 ≤ u 0) :
    archTerm u x ≤ u 0 * (1 - x⁻¹) ∧ archTerm u x ≤ (-2*u 0) * exp (-x) := by
  have hd : 0 < exp x - exp (-x) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have he : exp (-x/2) * exp (x/2) = 1 := by
    rw [← exp_add, show -x/2 + x/2 = 0 by ring, exp_zero]
  have he' : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have ht : archTerm u x = -2 * u 0 / (exp x - exp (-x)) := by
    rw [archTerm, h₁, h₂]
    congr 1
    linear_combination -2 * u 0 * he
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-2*x)) (exp_pos x).le
  rw [← exp_add, show -2*x+x = -x by ring] at h
  have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [he'] at hm
  have hl : (1-x) * (exp x - exp (-x)) ≤ 2*x := by
    rcases le_or_gt x 1 with h1 | h1
    · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hm hx.le]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le).trans (by positivity)
  rw [ht, div_le_iff₀ hd, div_le_iff₀ hd]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hl hu]
  · have hh : exp (-x) * (exp x - exp (-x)) ≤ 1 := by
      rw [mul_sub, he']
      exact sub_le_self _ (mul_self_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hh hu]

private theorem split_tail {f : ℝ → ℝ} {s t : ℝ} (h : s ≤ t)
    (hi : IntegrableOn f (Ioi s)) :
    (∫ x in Ioi s, f x) = (∫ x in Ioc s t, f x) + ∫ x in Ioi t, f x := by
  have hh := setIntegral_union (Ioc_disjoint_Ioi (le_refl t)) measurableSet_Ioi
    (hi.mono_set (show Ioc s t ⊆ Ioi s from fun _ hx => hx.1)) (hi.mono_set (Ioi_subset_Ioi h))
  rwa [Ioc_union_Ioi_eq_Ioi h] at hh

private theorem tail_estimate {u : ℝ → ℝ} (hi : IntegrableOn (archTerm u) (Ioi 0))
    (hu : 0 ≤ u 0) (hp : ∀ x, u x ≤ u 0) (hv : ∀ x, 1/64 < |x| → u x = 0) :
    (∫ x in Ioi 0, archTerm u x) ≤ (2/64 + 1 - 6*log 2 - 2/3) * u 0 := by
  let r : ℝ := 1/64
  have hr : 0 < r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have hi' := hi.mono_set (Ioi_subset_Ioi hr.le)
  have ht (x : ℝ) (hx : r < x) :=
    exterior (hr.trans hx) (hv x (by rw [abs_of_pos (hr.trans hx)]; exact hx))
      (hv (-x) (by rw [abs_neg, abs_of_pos (hr.trans hx)]; exact hx)) hu
  have h₁ : (∫ x in Ioc 0 r, archTerm u x) ≤ ∫ _ in Ioc (0:ℝ) r, u 0 * 2 := by
    apply setIntegral_mono_on (hi.mono_set (show Ioc 0 r ⊆ Ioi 0 from fun _ hx => hx.1))
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    intro x hx
    apply (ShortSupport.upper hp hu hx.1).trans
    exact mul_le_mul_of_nonneg_left (by
      unfold ShortSupport.envelope
      linarith [exp_le_one_iff.mpr (show -(1/2)*x ≤ 0 by linarith [hx.1])]) hu
  rw [setIntegral_const, volume_real_Ioc_of_le hr.le, smul_eq_mul] at h₁
  have hj : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc r 1) :=
    (continuousOn_id.inv₀ (fun _ hx => (hr.trans_le hx.1).ne') :
      ContinuousOn (fun x : ℝ => x⁻¹) (Icc r 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc r 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h₂ : (∫ x in Ioc r 1, archTerm u x) ≤ ∫ x in Ioc r 1, u 0 * (1 - x⁻¹) :=
    setIntegral_mono_on (hi'.mono_set (fun _ hx => hx.1)) ((hk.sub hj).const_mul _)
      measurableSet_Ioc fun x hx => (ht x hx.1).1
  rw [integral_const_mul, integral_sub hk hj, setIntegral_const, volume_real_Ioc_of_le hr1,
    smul_eq_mul, ← intervalIntegral.integral_of_le (f := fun x : ℝ => x⁻¹) hr1, integral_inv_of_pos hr zero_lt_one,
    show 1/r = 2^6 by norm_num [r], log_pow] at h₂
  have h₃ : (∫ x in Ioi 1, archTerm u x) ≤ ∫ x in Ioi 1, (-2*u 0) * exp (-x) :=
    setIntegral_mono_on (hi'.mono_set (Ioi_subset_Ioi hr1))
      ((integrableOn_exp_neg_Ioi 1).const_mul _) measurableSet_Ioi
        fun x hx => (ht x (hr1.trans_lt hx)).2
  rw [integral_const_mul, integral_exp_neg_Ioi, exp_neg] at h₃
  have he : 1/3 ≤ (exp 1)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) exp_one_lt_three.le
  rw [split_tail hr.le hi, split_tail hr1 hi']
  norm_num [r] at h₁ h₂
  linarith only [h₁, h₂, h₃, hu, mul_le_mul_of_nonneg_left he hu]

theorem strip_gap {a b : ℝ} (hb : b ≤ 1/64) {F : Band} (hf : F ∈ strip a b) :
    mass F / 8 ≤ defect F := by
  have hv (x : ℝ) (hx : 1/64 < |x|) := overlap_support hf x (hb.trans_lt hx)
  have hz (p : Nat.Primes) : weilNonArchimedean p (auto (row F)) = 0 := by
    apply weilNonArchimedean_eq_zero p.2.one_lt hv
    exact (show 1/64 < log 2 by linarith [log_two_gt_d9]).trans_le
      (log_le_log (by norm_num) (by exact_mod_cast p.2.two_le))
  have hl : log (4 * π) + eulerMascheroniConstant ≤ 4*log 2 + 2/3 := by
    have h := log_le_log (show 0 < 4 * π by positivity)
      (show 4 * π ≤ 2^4 by linarith [pi_lt_four])
    rw [log_pow] at h
    norm_num at h
    linarith [eulerMascheroniConstant_lt_two_thirds]
  have hm := mass_nonneg F
  have ht := tail_estimate (u := auto (row F))
    (archTerm_integrableOn (composed F F).property.1 (composed F F).property.2)
    hm (Energy.peak (smooth F).continuous (compact F)) hv
  have hd := moment_bound (by norm_num : (0:ℝ) < 1/64) (by norm_num) F hv
  unfold defect
  rw [intersection_eq]
  change _ ≤ 2 * forward F * backward F - (weilArchimedean (auto (row F)) +
    ∑' p : Nat.Primes, weilNonArchimedean p (auto (row F)))
  simp only [hz, tsum_zero, add_zero, weilArchimedean_eq]
  unfold mass at *
  linarith only [ht, hd, hm, mul_le_mul_of_nonneg_right hl hm,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le hm]

theorem Cut.short_psd {b : ℝ} (c : Cut b) (a : ℝ) (hb : b ≤ 1/64) :
    (c.matrix a).PosSemidef :=
  (c.psd_iff a).mpr fun F hf =>
    (div_nonneg (mass_nonneg F) (by norm_num : (0:ℝ) ≤ 8)).trans (strip_gap hb hf)

end
end WeilF1.Geometry.Plane
