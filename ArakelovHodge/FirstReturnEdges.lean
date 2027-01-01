import ArakelovHodge.FullStripResponse
import ArakelovHodge.FirstReturnConstants

/-!
# The square-mass cost of the prime return

Each shifted product is supported where the two copies of the strip
overlap. The two square terms are integrated on the opposite rational
edge intervals.
-/

open Real Set MeasureTheory

namespace WeilF1.Geometry.Plane

noncomputable section

set_option maxHeartbeats 1000000 in
theorem first_return_edges {a : ℝ} {F : Band} (hf : F ∈ strip a (7/10)) :
    (∑' p : Nat.Primes, weilNonArchimedean p (convolution F F)) ≤
      (491/1000) * ((∫ t in Icc a (a+7/1000), row F t ^ 2) +
        ∫ t in Icc (a+7/10-7/1000) (a+7/10), row F t ^ 2) := by
  let h := log (2 : ℝ)
  let g := fun t : ℝ => row F t ^ 2
  have hc : Continuous g := (smooth F).continuous.pow 2
  have h0 : 0 < h := by dsimp only [h]; linarith only [log_two_gt_d9]
  have hb : h ≤ 7/10 := by dsimp only [h]; linarith only [log_two_lt_d9]
  have hw := FirstReturnConstants.edge_start
  have hab : a+h ≤ a+7/10 := by linarith
  have hp : convolution F F h = ∫ t in Icc (a+h) (a+7/10), row F t * row F (t-h) := by
    rw [convolution_row]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_cases h₁ : a+h ≤ t
    · have h₂ : ¬t ≤ a+7/10 := fun hh => ht ⟨h₁, hh⟩
      rw [hf t (fun hh => h₂ hh.2), zero_mul]
    · have h₂ : ¬a ≤ t-h := by linarith
      rw [hf (t-h) (fun hh => h₂ hh.1), mul_zero]
  have hn : convolution F F (-h) = convolution F F h := by
    rw [convolution_row, convolution_row,
      ← integral_sub_right_eq_self (fun t => row F t * row F (t - -h)) h]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change row F (t-h) * row F (t-h - -h) = row F t * row F (t-h)
      rw [show t-h - -h = t by ring, mul_comm]
  have hbound :
      2 * convolution F F h ≤ (∫ t in Icc (a+h) (a+7/10), g t) +
        ∫ t in Icc a (a+7/10-h), g t := by
    rw [hp, ← integral_const_mul]
    have hi (d : ℝ) : Continuous (fun t => g (t-d)) := hc.comp
      (continuous_id.sub continuous_const)
    have H : (∫ t in Icc (a+h) (a+7/10), 2 * (row F t * row F (t-h))) ≤
        ∫ t in Icc (a+h) (a+7/10), g t + g (t-h) := by
      apply setIntegral_mono_on (((smooth F).continuous.mul
        ((smooth F).continuous.comp (continuous_id.sub continuous_const))).integrableOn_Icc.const_mul _)
        ((hc.add (hi h)).integrableOn_Icc) measurableSet_Icc
      intro t _
      change 2 * (row F t * row F (t-h)) ≤ row F t ^ 2 + row F (t-h) ^ 2
      nlinarith only [sq_nonneg (row F t - row F (t-h))]
    rw [integral_add hc.integrableOn_Icc (hi h).integrableOn_Icc,
      integral_Icc_eq_integral_Ioc (f := fun t => g (t-h)),
      ← intervalIntegral.integral_of_le (f := fun t => g (t-h)) hab,
      intervalIntegral.integral_comp_sub_right,
      add_sub_cancel_right, intervalIntegral.integral_of_le (by linarith : a ≤ a+7/10-h),
      ← integral_Icc_eq_integral_Ioc] at H
    exact H
  have hleft : (∫ t in Icc a (a+7/10-h), g t) ≤ ∫ t in Icc a (a+7/1000), g t := by
    apply setIntegral_mono_set hc.integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    exact Filter.Eventually.of_forall fun _ ht => ⟨ht.1, by dsimp only [h] at ht; linarith [ht.2]⟩
  have hright : (∫ t in Icc (a+h) (a+7/10), g t) ≤ ∫ t in Icc (a+7/10-7/1000) (a+7/10), g t := by
    apply setIntegral_mono_set hc.integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    exact Filter.Eventually.of_forall fun _ ht => ⟨by dsimp only [h] at ht; linarith [ht.1], ht.2⟩
  rw [primeSum_first (by linarith only [log_three_gt_d9])
    (fun _ h => mixed_overlap_support hf hf h)]
  change h * exp (-h/2) * (convolution F F h + convolution F F (-h)) ≤ _
  rw [hn]
  have hcoef : 0 ≤ h * exp (-h/2) := mul_nonneg h0.le (exp_pos _).le
  have H := mul_le_mul_of_nonneg_left (hbound.trans (add_le_add hright hleft)) hcoef
  have hm : 0 ≤ (∫ t in Icc a (a+7/1000), g t) +
      ∫ t in Icc (a+7/10-7/1000) (a+7/10), g t :=
    add_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg (row F t))
      (setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg (row F t))
  have H' := mul_le_mul_of_nonneg_right FirstReturnConstants.prime_coefficient hm
  calc
    h * exp (-h / 2) * (convolution F F h + convolution F F h) =
        h * exp (-h / 2) * (2 * convolution F F h) := by ring
    _ ≤ h * exp (-h / 2) * ((∫ t in Icc a (a+7/1000), g t) +
        ∫ t in Icc (a+7/10-7/1000) (a+7/10), g t) := by simpa only [add_comm] using H
    _ ≤ _ := H'

end

end WeilF1.Geometry.Plane
