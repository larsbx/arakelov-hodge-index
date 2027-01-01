import ArakelovHodge.BandClusters

/-!
# Polynomial lower bounds on a fixed interval

The normal density is not integrable at zero. On a fixed interval
polynomials below it can therefore have arbitrarily large integral.
The polynomial may be negative. It is always multiplied by a
nonnegative autocorrelation drop in the application.
-/

open Real Set MeasureTheory Polynomial
namespace WeilF1.Geometry.Plane
noncomputable section

def weightIntegral (b : ℝ) (p : ℝ[X]) :=
  ∫ x in Ioc 0 b, p.eval x + p.eval (-x)

def Below (b : ℝ) (p : ℝ[X]) : Prop :=
  ∀ x ∈ Ioc 0 b, p.eval x ≤ exp (x/2) / (exp x - exp (-x)) ∧
    p.eval (-x) ≤ exp (x/2) / (exp x - exp (-x))

private theorem inverse_le {b x : ℝ} (hx : x ∈ Ioc 0 b) :
    (1 / (2 * exp b)) / x ≤ exp (x/2) / (exp x - exp (-x)) := by
  have hp : 0 < x := hx.1
  have hd : 0 < exp x - exp (-x) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have he : exp (-2 * x) * exp x = exp (-x) := by rw [← exp_add]; ring_nf
  have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (-2*x)) (exp_pos x).le
  rw [he] at hu
  rw [div_div]
  have h₁ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx.2) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (half_pos hp).le)
    (show 0 ≤ 2 * exp b * x by positivity)
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith only [hu, h₁, h₂]

private theorem choose_radius {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (D : ℝ) :
    ∃ r, 0 < r ∧ r ≤ b ∧ D ≤ c * (log b - log r) := by
  let r := min b (exp (log b - D / c))
  have hr : 0 < r := by unfold r; positivity
  have hh := log_le_log hr (show r ≤ exp (log b - D/c) from min_le_right _ _)
  rw [log_exp] at hh
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  rw [mul_comm, ← div_le_iff₀ hc]
  linarith

theorem large_minorant {b : ℝ} (hb : 0 < b) (D : ℝ) :
    ∃ p : ℝ[X], Below b p ∧ D ≤ weightIntegral b p := by
  let c := 1 / (2 * exp b)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨r, hr, hrb, hD⟩ := choose_radius hb hc (D + 4*b)
  let w := fun t : ℝ => c / max r |t|
  have hw : Continuous w :=
    continuous_const.div (continuous_const.max continuous_abs)
      (fun t => (hr.trans_le (le_max_left _ _)).ne')
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-b) b w hw.continuousOn 1 one_pos
  let p := q - 1
  have hp (t : ℝ) (ht : |t| ≤ b) : w t - 2 ≤ p.eval t ∧ p.eval t ≤ w t := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hq t (abs_le.mp ht))
    simp only [p, eval_sub, eval_one]
    constructor <;> linarith
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    have h (t : ℝ) (ht : |t| = x) : p.eval t ≤ exp (x/2) / (exp x - exp (-x)) := by
      apply (hp t (ht.trans_le hx.2)).2.trans
      unfold w
      rw [ht]
      exact (div_le_div_of_nonneg_left hc.le hx.1 (le_max_right _ _)).trans (inverse_le hx)
    exact ⟨h x (abs_of_pos hx.1), h (-x) (by rw [abs_neg, abs_of_pos hx.1])⟩
  have hi : IntegrableOn w (Ioc 0 b) := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlo : c * (log b - log r) ≤ ∫ x in Ioc 0 b, w x := by
    have he : (∫ x in Ioc r b, w x) = c * (log b - log r) := by
      calc
        _ = ∫ x in Ioc r b, c * x⁻¹ := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro x hx
          simp only [w, abs_of_pos (hr.trans hx.1), max_eq_right hx.1.le, div_eq_mul_inv]
        _ = _ := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hrb,
            integral_inv_of_pos hr hb, log_div hb.ne' hr.ne']
    rw [← he]
    apply setIntegral_mono_set hi
    · exact Filter.Eventually.of_forall fun t => div_nonneg hc.le (hr.le.trans (le_max_left _ _))
    exact Filter.Eventually.of_forall fun _ h => ⟨hr.trans h.1, h.2⟩
  have hil : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Ioc 0 b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hsum : Continuous (fun t : ℝ => p.eval t + p.eval (-t)) :=
    p.continuous.add (p.continuous.comp continuous_neg)
  have he : (∫ t in Ioc 0 b, w t - 4) ≤ weightIntegral b p := by
    apply setIntegral_mono_on (hi.sub hil)
      (hsum.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    have ht' : |t| ≤ b := (abs_of_pos ht.1).trans_le ht.2
    have h₁ := (hp t ht').1
    have h₂ := (hp (-t) (by rw [abs_neg]; exact ht')).1
    have hn : 0 ≤ w (-t) := div_nonneg hc.le (hr.le.trans (le_max_left _ _))
    change w t - 4 ≤ _
    linarith only [h₁, h₂, hn]
  rw [integral_sub hi hil, setIntegral_const, volume_real_Ioc_of_le hb.le,
    sub_zero, smul_eq_mul] at he
  linarith only [he, hlo, hD]

end
end WeilF1.Geometry.Plane
