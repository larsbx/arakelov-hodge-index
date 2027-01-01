import ArakelovHodge.FirstReturnEdges
import ArakelovHodge.LogarithmicMinorant
import ArakelovHodge.FirstReturnKernel

/-!
# Lower comparison for the actual first-return defect

The exterior logarithms are evaluated on the open strip. No endpoint
value of the logarithmic potential enters the integrated inequality.
-/

open Real Set MeasureTheory WeilF1.LogarithmicMoments
open scoped Interval
namespace WeilF1.Geometry.Plane
noncomputable section

def regular (x : ℝ) := 2*cosh (x/2) - archRegularKernel x

private theorem regular_bound {x : ℝ} (hx : 0 < x) (hb : x ≤ width) :
    |regular x - FirstReturnKernel.model x| ≤ 1/1000000 := by
  rw [regular, archRegularKernel, show ∀ a b c : ℝ, a - (b - c) = a - b + c from
    fun _ _ _ => by ring]
  exact FirstReturnKernel.model_error hx hb

private def side (F : Band) (t s : ℝ) :=
  (row F s - row F t) / (2*|t-s|) + row F s * archRegularKernel |t-s|

private theorem arch_bound {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ width) :
    |archRegularKernel x| ≤ 2*cosh (width/2) + 3 := by
  have hp := one_le_cosh (width/2)
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    norm_num [archRegularKernel]
    <;> linarith
  have hc : cosh (x/2) ≤ cosh (width/2) :=
    cosh_le_cosh_of_nonneg_of_le (by positivity) (by linarith)
  have he := abs_le.mp (regular_bound h hb)
  unfold regular at he
  have hm := abs_le.mp (FirstReturnKernel.model_variation hx hb)
  exact abs_le.mpr ⟨by linarith [one_le_cosh (x/2)], by linarith⟩

private theorem row_bounds (F : Band) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ (∀ t, |row F t| ≤ M) ∧
      ∀ t s, |row F t - row F s| ≤ L * |t-s| := by
  obtain ⟨L,hL⟩ := (smooth F).lipschitzWith_of_hasCompactSupport (compact F) (by norm_num)
  obtain ⟨M,hM⟩ := (smooth F).continuous.bounded_above_of_compact_support (compact F)
  simp only [Real.norm_eq_abs] at hM
  exact ⟨L,M,L.2,(abs_nonneg _).trans (hM 0),hM,fun t s => by
    simpa only [Real.dist_eq] using hL.dist_le_mul t s⟩

private theorem div_bound {F : Band} {L : ℝ} (hl : 0 ≤ L)
    (hL : ∀ t s, |row F t - row F s| ≤ L * |t-s|) (t s : ℝ) :
    |(row F s - row F t) / (2*|t-s|)| ≤ L/2 := by
  by_cases h : t = s
  · simp [h,hl]
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*|t-s|), abs_sub_comm,
    div_le_iff₀ (by positivity : 0 < 2*|t-s|)]
  linarith only [hL t s]

private theorem side_int (F : Band) (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : t-width ≤ a) (hb : b ≤ t+width) :
    IntervalIntegrable (side F t) volume a b := by
  obtain ⟨L,M,hl,_,hM,hL⟩ := row_bounds F
  have hm : Measurable (side F t) := by
    have hc := (smooth F).continuous
    unfold side archRegularKernel
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply Integrable.mono' (integrableOn_const
    (C := L/2 + M*(2*cosh (width/2)+3)) measure_Ioc_lt_top.ne)
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  refine add_le_add (div_bound hl hL t s) ?_
  rw [abs_mul]
  have hd : |t-s| ≤ width := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact mul_le_mul (hM s) (arch_bound (abs_nonneg _) hd) (abs_nonneg _) (by linarith [hM s,abs_nonneg (row F s)])


private theorem arch_strip {F : Band} (hf : F ∈ strip 0 width)
    {t : ℝ} (ht : t ∈ Ioo 0 width) :
    archResponse F t =
      (log (π*width) + eulerMascheroniConstant + log (1-(coord t)^2)/2) * row F t +
        ∫ s in Icc 0 width, side F t s := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hw := width_pos
  have hL := side_int F t (a := t-width) (b := t) (by linarith) le_rfl (by linarith)
  have hR := side_int F t (a := t) (b := t+width) (by linarith) (by linarith) le_rfl
  have hl : IntervalIntegrable (fun x => side F t (t-x)) volume 0 width := by
    simpa only [sub_self, sub_sub_cancel] using hL.symm.comp_sub_left t
  have hr : IntervalIntegrable (fun x => side F t (t+x)) volume 0 width := by
    simpa only [sub_self, add_sub_cancel_left] using hR.comp_add_left t
  have hcol : (∫ x in (0:ℝ)..width, archColumn F t x) =
      (∫ s in t-width..t+width, side F t s) +
        row F t * (∫ x in (0:ℝ)..width, 1/x - 2/(exp x-exp (-x))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR]
    have he : (∫ x in (0:ℝ)..width, side F t (t-x)) = ∫ s in t-width..t, side F t s := by
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    have he' : (∫ x in (0:ℝ)..width, side F t (t+x)) = ∫ s in t..t+width, side F t s := by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    rw [← he, ← he', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hl hr,
      ← intervalIntegral.integral_add (hl.add hr) ((arch_scalar_integral hw).1.const_mul _)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hw.le] at hx
    rw [archColumn_split, side, side, sub_sub_cancel, show t-(t+x) = -x by ring,
      abs_neg, abs_of_nonneg hx.1]
    ring
  have hleft : (∫ s in t-width..0, side F t s) = -row F t / 2 * log (width/t) := by
    rw [← integral_one_div_of_pos ht0 hw, ← intervalIntegral.integral_const_mul]
    have he : (∫ x in t..width, -row F t / 2 * (1/x)) =
        ∫ s in t-width..0, -row F t / 2 * (1/(t-s)) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => -row F t / 2 * (1/x)),
        sub_zero, sub_sub_cancel]
    rw [he]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by linarith : t-width ≤ 0)]
    have hn : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, ae_restrict_of_ae hn] with s hs hn'
    have hneg := lt_of_le_of_ne hs.2 hn'
    rw [side, hf s (fun h => hneg.not_ge h.1), abs_of_pos (by linarith : 0 < t-s)]
    ring
  have hright : (∫ s in width..t+width, side F t s) =
      -row F t / 2 * log (width/(width-t)) := by
    rw [← integral_one_div_of_pos (sub_pos.mpr ht1) hw, ← intervalIntegral.integral_const_mul]
    have he : (∫ x in width-t..width, -row F t / 2 * (1/x)) =
        ∫ s in width..t+width, -row F t / 2 * (1/(s-t)) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => -row F t / 2 * (1/x)),
        add_sub_cancel_left]
    rw [he]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by linarith : width ≤ t+width)]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    rw [side, hf s (fun h => by linarith [h.2,hs.1]), abs_of_neg (by linarith [hs.1] : t-s < 0), neg_sub]
    ring
  have hz : 1-(coord t)^2 = 4*t*(width-t)/width^2 := by
    unfold coord
    field_simp
    ring
  have he := arch_scalar_split hw
  have ha : t ∈ Icc 0 (0+width) := by simpa using (Ioo_subset_Icc_self ht)
  rw [archResponse_bounded hw hf ha, hcol,
    ← intervalIntegral.integral_add_adjacent_intervals
      (side_int F t (a := t-width) (b := 0) (by linarith) le_rfl (by linarith))
      (side_int F t (by linarith : 0 ≤ t+width) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (side_int F t hw.le (by linarith) (by linarith))
      (side_int F t (by linarith : width ≤ t+width) (by linarith) le_rfl),
    hleft, hright, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw.le, hz]
  have hw' := sub_pos.mpr ht1
  rw [log_div hw.ne' (by norm_num)] at he
  rw [log_div hw.ne' ht0.ne', log_div hw.ne' hw'.ne',
    log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) hw'.ne',
    log_mul (by norm_num) ht0.ne', log_mul pi_pos.ne' hw.ne', log_mul (by norm_num) pi_pos.ne',
    show log (4 : ℝ) = 2 * log 2 by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num]
  push_cast
  linarith only [congrArg (fun u => u * row F t) he]

end
end WeilF1.Geometry.Plane
