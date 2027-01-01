import ArakelovHodge.FirstReturnEdges
import ArakelovHodge.FirstReturnGap
import ArakelovHodge.FirstReturnCertificate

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
    cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by positivity : 0 ≤ x/2),
        abs_of_nonneg (by have := width_pos; positivity : 0 ≤ width/2)]
      linarith)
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
  · simp [h]; positivity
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
    (C := L/2 + M*(2*cosh (width/2)+3))
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne)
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
    simp only [Pi.add_apply, archColumn_split, side, sub_sub_cancel, show t-(t+x) = -x by ring,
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
    rw [mul_comm (2:ℝ) (t-s), div_mul_eq_div_div]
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
    rw [mul_comm (2:ℝ) (s-t), div_mul_eq_div_div]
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

private theorem ruling_row {F : Band} (hf : F ∈ strip 0 width) (t : ℝ) :
    rulingResponse F t = ∫ s in Icc 0 width, row F s * (2 * cosh (|t-s|/2)) := by
  have hw (s : ℝ) : 2 * cosh (|t-s|/2) =
      exp (t/2) * exp (-s/2) + exp (-t/2) * (exp (-s/2)*exp s) := by
    rw [show |t-s|/2 = |(t-s)/2| by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)],
      cosh_abs, cosh_eq, ← exp_add (t/2), ← exp_add (-s/2), ← exp_add (-t/2),
      show t/2 + -s/2 = (t-s)/2 by ring, show -t/2 + (-s/2+s) = -((t-s)/2) by ring]
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun s => row F s * (2 * cosh (|t-s|/2)))
    (s := Icc 0 width) (fun s hs => by rw [hf s (by simpa using hs), zero_mul])]
  have h₁ : Integrable (fun s => row F s * exp (-s/2)) :=
    ((smooth F).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (compact F).mul_right
  have h₂ : Integrable (fun s => row F s * (exp (-s/2)*exp s)) :=
    ((smooth F).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (compact F).mul_right
  simp_rw [hw, show ∀ a b c d e : ℝ, a * (b*c + d*e) = b*(a*c) + d*(a*e)
    from fun _ _ _ _ _ => by ring]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul,
    rulingResponse, ← exp_add, show -t/2+t = t/2 by ring]
  rfl

private def diffRow (F : Band) (t s : ℝ) := (row F t - row F s) / (2*|t-s|)
private def pairRow (F : Band) (t s : ℝ) := row F t * diffRow F t s
private def regRow (F : Band) (t s : ℝ) := row F t * row F s * regular |t-s|

private theorem diff_int (F : Band) (t : ℝ) :
    IntegrableOn (diffRow F t) (Icc 0 width) := by
  obtain ⟨L,_,hl,_,_,hL⟩ := row_bounds F
  have h := (smooth F).continuous
  apply Integrable.mono' (integrableOn_const (C := L/2) isCompact_Icc.measure_ne_top)
    (by apply Measurable.aestronglyMeasurable; unfold diffRow; fun_prop)
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, diffRow, abs_div, abs_sub_comm (row F t), ← abs_div]
    exact div_bound hl hL t s

private theorem strip_row {F : Band} (hf : F ∈ strip 0 width) {t : ℝ} (ht : t ∈ Ioo 0 width) :
    row F t * (rulingResponse F t - archResponse F t) =
      (∫ s in Icc 0 width, pairRow F t s) + (∫ s in Icc 0 width, regRow F t s) +
      row F t ^ 2 * (-log (π*width) - eulerMascheroniConstant - log (1-(coord t)^2)/2) := by
  let R := fun s => row F s * (2 * cosh (|t-s|/2))
  have hc := (smooth F).continuous
  have hr : IntegrableOn R (Icc 0 width) := (show Continuous R by unfold R; fun_prop).integrableOn_Icc
  have hi := side_int F t width_pos.le (by linarith [ht.2]) (by linarith [ht.1])
  have hs : IntegrableOn (side F t) (Icc 0 width) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le width_pos.le).mp hi
  have he : regRow F t = fun s => row F t * (R s - side F t s - diffRow F t s) := by
    funext s
    unfold regRow regular R side diffRow
    ring
  have hi' : IntegrableOn (fun s => R s - side F t s) (Icc 0 width) := hr.sub hs
  have he' : (∫ s in Icc 0 width, regRow F t s) =
      row F t * ((∫ s in Icc 0 width, R s) - (∫ s in Icc 0 width, side F t s) -
        ∫ s in Icc 0 width, diffRow F t s) := by
    rw [he, integral_const_mul, integral_sub hi' (diff_int F t), integral_sub hr hs]
  rw [arch_strip hf ht, ruling_row hf, he']
  unfold pairRow R
  rw [integral_const_mul]
  ring

private abbrev μI := (volume : Measure ℝ).restrict (Icc 0 width)

private theorem pair_int (F : Band) :
    Integrable (Function.uncurry (pairRow F)) (μI.prod μI) := by
  obtain ⟨L,M,hl,_,hM,hL⟩ := row_bounds F
  have hc := (smooth F).continuous
  unfold μI
  rw [Measure.prod_restrict]
  apply Integrable.mono' (integrableOn_const (C := M*(L/2))
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top)
    (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry pairRow diffRow; fun_prop)
  apply Filter.Eventually.of_forall
  rintro ⟨t,s⟩
  change ‖row F t * ((row F t-row F s)/(2*|t-s|))‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_sub_comm (row F t),← abs_div]
  exact mul_le_mul (hM t) (div_bound hl hL t s) (abs_nonneg _) ((abs_nonneg _).trans (hM t))

private theorem pair_energy (F : Band) :
    (∫ t, ∫ s, pairRow F t s ∂μI ∂μI) = energy (row F) := by
  let P := Function.uncurry (pairRow F)
  have hi : Integrable P (μI.prod μI) := pair_int F
  have hj : Integrable (fun z => P z.swap) (μI.prod μI) := hi.swap
  have he (t s : ℝ) : (row F t - row F s)^2 / |t-s| = 2*(P (t,s) + P (s,t)) := by
    simp only [P, Function.uncurry, pairRow, diffRow, abs_sub_comm s t]
    ring
  unfold energy
  simp_rw [he, integral_const_mul]
  change (∫ t, ∫ s, P (t,s) ∂μI ∂μI) =
    2 * (∫ t, ∫ s, P (t,s) + P (t,s).swap ∂μI ∂μI) / 4
  have hij : Integrable (fun z => P z + P z.swap) (μI.prod μI) := hi.add hj
  rw [← integral_prod _ hi, ← integral_prod _ hij]
  change _ = 2 * (∫ z, P z + P z.swap ∂μI.prod μI) / 4
  rw [integral_add hi hj, integral_prod_swap P]
  ring

private def edges (F : Band) (t : ℝ) := row F t ^ 2 * edge |coord t|

private theorem edge_integral {F : Band} (hf : F ∈ strip 0 width) :
    Integrable (edges F) μI ∧
    (∑' p : Nat.Primes, weilNonArchimedean p (convolution F F)) ≤ ∫ t, edges F t ∂μI := by
  let A := Ico (0:ℝ) (7/1000)
  let B := Ioc (width-7/1000) width
  let g := fun t => row F t ^ 2
  have hA : A ⊆ Icc 0 width := by
    intro t ht
    exact ⟨ht.1, ht.2.le.trans (by norm_num [width])⟩
  have hB : B ⊆ Icc 0 width := by
    intro t ht
    exact ⟨le_trans (by norm_num [width]) ht.1.le,ht.2⟩
  have h : edges F =ᵐ[μI] fun t => (491/1000) * (A.indicator g t + B.indicator g t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    unfold edges edge coord A B g
    have he : 49/50 < |2*t/width-1| ↔ t < 7/1000 ∨ width-7/1000 < t := by
      rw [lt_abs]
      unfold width
      constructor <;> rintro (h|h)
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
    simp only [Set.indicator, mem_Ico, mem_Ioc, ht.1, ht.2, true_and, and_true, he]
    by_cases hl : t < 7/1000
    · have hr : ¬width-7/1000 < t := by unfold width; linarith
      simp [hl,hr,mul_comm]
    · by_cases hr : width-7/1000 < t <;> simp [hl,hr,mul_comm]
  have hi : Integrable g μI := ((smooth F).continuous.pow 2).integrableOn_Icc
  have h₁ := hi.indicator (measurableSet_Ico (a := (0:ℝ)) (b := 7/1000))
  have h₂ := hi.indicator (measurableSet_Ioc (a := width-7/1000) (b := width))
  refine ⟨((h₁.add h₂).const_mul _).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_const_mul, integral_add h₁ h₂, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ioc]
  unfold μI
  rw [Measure.restrict_restrict_of_subset hA, Measure.restrict_restrict_of_subset hB,
    ← integral_Icc_eq_integral_Ico, ← integral_Icc_eq_integral_Ioc]
  simpa only [zero_add, width, g] using first_return_edges hf

private theorem potential_lower {t : ℝ} (ht : t ∈ Ioo 0 width) :
    WeilF1.LogarithmicMoments.weight t + edge |coord t| + width * (1/1000000) ≤
      -log (π*width) - eulerMascheroniConstant - log (1-(coord t)^2)/2 := by
  have hz : |coord t| < 1 := by
    unfold coord width
    unfold width at ht
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := FirstReturnConstants.log_potential_lower (z := |coord t|) (by rwa [abs_abs]) 12
  rw [sq_abs] at h
  rw [WeilF1.LogarithmicMoments.weight, sub_add_cancel, potential]
  have hb : (-1.3655 : ℝ) + width * (1/1000000) ≤
      -log (π*width) - eulerMascheroniConstant := FirstReturnConstants.baseline
  linarith only [h,hb]

set_option maxHeartbeats 1500000 in
/-- The rational comparison lies below the defect of every smooth strip row. -/
theorem comparison_le_defect {F : Band} (hf : F ∈ strip 0 width) :
    WeilF1.LogarithmicMoments.comparison (row F) ≤ defect F := by
  let f := row F
  let U := fun t => f t * (rulingResponse F t - archResponse F t)
  have hc : Continuous f := (smooth F).continuous
  have hr : Continuous (rulingResponse F) := by unfold rulingResponse; fun_prop
  have hu : Integrable U μI :=
    (hc.mul (hr.sub (archResponse_continuous F))).integrableOn_Icc
  have heq : (∫ t, U t ∂μI) = defect F +
      (∑' p : Nat.Primes, weilNonArchimedean p (convolution F F)) := by
    have h₁ : Integrable (fun t => row F t * rulingResponse F t) := (hc.mul hr).integrable_of_hasCompactSupport (compact F).mul_right
    have h₂ : Integrable (fun t => row F t * archResponse F t) := (hc.mul (archResponse_continuous F)).integrable_of_hasCompactSupport (compact F).mul_right
    have hz : ∀ t ∉ Icc 0 width, U t = 0 := fun t ht => by
      unfold U f
      rw [hf t (by simpa using ht), zero_mul]
    unfold μI
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simp only [U, f, mul_sub]
    erw [integral_sub h₁ h₂, rulingResponse_rep, ← archResponse_rep, defect, intersection_eq]
    unfold K
    ring
  obtain ⟨hedge,hprime⟩ := edge_integral hf
  have hk := kernel_lower (K := regular) (J := FirstReturnKernel.model) hc
    (show (0:ℝ) ≤ 1/1000000 by norm_num) (by unfold regular archRegularKernel; fun_prop)
    FirstReturnKernel.model_continuous (fun _ hx hb => regular_bound hx hb)
  have hpair : Integrable (fun t => ∫ s, pairRow F t s ∂μI) μI :=
    (pair_int F).integral_prod_left
  have hreg : Integrable (fun t => ∫ s, regRow F t s ∂μI) μI := hk.1
  have hw : Integrable (fun t => f t ^ 2 * WeilF1.LogarithmicMoments.weight t) μI := weighted_int hc
  have hm : Integrable (fun t => width*(1/1000000) * f t ^ 2) μI :=
    (hc.pow 2).integrableOn_Icc.const_mul _
  have h : (∫ t, (∫ s, pairRow F t s ∂μI) + (∫ s, regRow F t s ∂μI) +
      f t ^ 2 * WeilF1.LogarithmicMoments.weight t + edges F t + width*(1/1000000) * f t ^ 2 ∂μI) ≤
      ∫ t, U t ∂μI := by
    apply integral_mono_ae ((((hpair.add hreg).add hw).add hedge).add hm) hu
    have hopen : ∀ᵐ t ∂μI, t ∈ Ioo 0 width := by
      unfold μI
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hopen] with t ht
    simp only [Pi.add_apply, U, f, edges, μI, strip_row hf ht]
    linarith only [mul_le_mul_of_nonneg_left (potential_lower ht) (sq_nonneg (row F t))]
  erw [integral_add (((hpair.add hreg).add hw).add hedge) hm,
    integral_add ((hpair.add hreg).add hw) hedge, integral_add (hpair.add hreg) hw,
    integral_add hpair hreg, integral_const_mul (width*(1/1000000)), pair_energy, heq] at h
  change energy f + kernelForm regular f + weighted f + (∫ t, edges F t ∂μI) +
    width*(1/1000000)*WeilF1.LogarithmicMoments.mass f ≤ _ at h
  change energy f + weighted f + kernelForm FirstReturnKernel.model f ≤ _
  linarith only [h,hprime,hk.2]

/-- A sign on every translate and substrip for the codimension-33 kernel.
The moments are measured about the left endpoint of the strip. -/
theorem high_strip_sign {a b : ℝ} (hb : b ≤ width) {F : Band} (hf : F ∈ strip a b)
    (hm : ∀ k < 33, (∫ t, row F t * (t-a)^k) = 0) :
    0 ≤ defect F := by
  let G := translateRow (-a) F
  have hz := translateRow_mem (-a) hf
  rw [add_neg_cancel] at hz
  have hg : G ∈ strip 0 width := by
    intro t ht
    exact hz t fun h => ht ⟨h.1, by linarith [h.2]⟩
  have hgm (k : ℕ) (hk : k < 33) : (∫ t in Icc 0 width, row G t * t ^ k) = 0 := by
    have hv (t : ℝ) (ht : t ∉ Icc 0 width) : row G t * t ^ k = 0 := by
      rw [hg t (by simpa using ht), zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv,
      ← hm k hk, ← integral_sub_right_eq_self (fun t => row F t * (t-a)^k) (-a)]
    simp only [G, row_translateRow, sub_neg_eq_add, add_sub_cancel_right]
  obtain ⟨L,_,_,_,_,hL⟩ := row_bounds G
  have hd := (high_gap (smooth G).continuous
    (L := L) (fun t _ s _ => hL t s) hgm).trans (comparison_le_defect hg)
  rw [← translateRow_defect (-a) F]
  exact (mul_nonneg (by norm_num) (WeilF1.LogarithmicMoments.mass_nonneg (row G))).trans hd

end
end WeilF1.Geometry.Plane
