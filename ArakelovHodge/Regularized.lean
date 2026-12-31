import ArakelovHodge.WeilGeometry

/-!
# N6. Sharp cutoff at the real place

Work in centred log coordinates. The punctured integral, the coefficient of
the divergent counterterm and the finite contact term are separate data.
-/

open Real Set MeasureTheory Filter Topology
open scoped CompactlySupported Convolution ContDiff

namespace WeilF1.Geometry
noncomputable section

def raw (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (h x + h (-x)) * exp (x / 2) / (exp x - exp (-x))

def pole (x : ℝ) : ℝ := 2 / (exp x - exp (-x))

/-- Primitive of the pole fixed by vanishing at infinity. -/
def counter (ε : ℝ) : ℝ := log ((1 - exp (-ε)) / (1 + exp (-ε)))

theorem counter_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt counter (pole x) x := by
  have hp : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hq : 0 < 1 + exp (-x) := by positivity
  have he := (hasDerivAt_id' x).neg.exp
  have hd := ((he.const_sub 1).div (he.const_add 1) hq.ne').log (div_pos hp hq).ne'
  have e : exp x - exp (-x) = (1 - exp (-x)) * (1 + exp (-x)) / exp (-x) := by
    rw [eq_div_iff (exp_pos _).ne']
    have h : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linarith
  unfold counter pole
  rw [e]
  convert hd using 1
  simp only [Pi.neg_apply, Pi.div_apply]
  field_simp
  <;> ring

theorem counter_top : Tendsto counter atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have r := (h.const_sub 1).div (h.const_add 1) (by norm_num)
  simpa using! r.log (by norm_num)

theorem counter_bot : Tendsto counter (𝓝[>] 0) atBot := by
  apply tendsto_log_nhdsGT_zero.comp (f := fun x : ℝ => (1 - exp (-x)) / (1 + exp (-x)))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (continuousAt_id (x := (0 : ℝ))).neg.rexp)
    simpa using! (h.const_sub 1).div (h.const_add 1) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < (1 - exp (-x)) / (1 + exp (-x))
    exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))) (by positivity)

theorem raw_split (h : ℝ → ℝ) :
    raw h = fun x => archTerm h x + h 0 * pole x := by
  funext x
  unfold raw archTerm pole
  rw [← mul_div_assoc, ← add_div]
  congr 1
  have e : exp (-x / 2) * exp (x / 2) = 1 := by
    rw [← exp_add, show -x / 2 + x / 2 = 0 by ring, exp_zero]
  linear_combination 2 * h 0 * e

/-- Use the same contact coefficient in the finite local term and the subtraction. -/
def cutoff (h : ℝ → ℝ) (c ε : ℝ) : ℝ :=
  (log (4 * π) + eulerMascheroniConstant) * c +
    ((∫ x in Ioi ε, raw h x) + c * counter ε)

variable {h : ℝ → ℝ}

theorem cutoff_eq (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) {ε : ℝ}
    (hε : 0 < ε) :
    cutoff h (h 0) ε = (log (4 * π) + eulerMascheroniConstant) * h 0 +
      ∫ x in Ioi ε, archTerm h x := by
  have d : ∀ x ∈ Ici ε, HasDerivAt counter (pole x) x :=
    fun _ hx => counter_deriv (lt_of_lt_of_le hε hx)
  have p : ∀ x ∈ Ioi ε, 0 ≤ pole x := by
    intro x hx
    exact div_nonneg (by norm_num) (sub_nonneg.mpr (exp_le_exp.mpr
      (neg_le_self (hε.trans hx).le)))
  have hi := integrableOn_Ioi_deriv_of_nonneg' d p counter_top
  have ha := (archTerm_integrableOn hd hc).mono_set (Ioi_subset_Ioi hε.le)
  rw [cutoff, raw_split, integral_add ha (hi.const_mul _), integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_nonneg' d p counter_top]
  ring

theorem cutoff_limit (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    Tendsto (cutoff h (h 0)) (𝓝[>] 0) (𝓝 (weilArchimedean h)) := by
  have hi := (archTerm_integrableOn hd hc).continuousWithinAt_Ici_primitive_Ioi
  apply ((hi.mono Ioi_subset_Ici_self).tendsto.const_add
    ((log (4 * π) + eulerMascheroniConstant) * h 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cutoff_eq hd hc hε).symm

/-- Any incorrect coefficient leaves a divergent logarithm. -/
theorem cutoff_limit_iff (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (c L : ℝ) :
    Tendsto (cutoff h c) (𝓝[>] 0) (𝓝 L) ↔ c = h 0 ∧ L = weilArchimedean h := by
  constructor
  · intro hl
    have he : c = h 0 := by
      by_contra hn
      have hne := sub_ne_zero.mpr hn
      have ht := ((hl.sub (cutoff_limit hd hc)).div_const (c - h 0)).sub_const
        (log (4 * π) + eulerMascheroniConstant)
      apply not_tendsto_nhds_of_tendsto_atBot counter_bot _ (ht.congr' ?_)
      filter_upwards with ε
      simp only [cutoff]
      field_simp
      ring
    subst c
    exact ⟨rfl, tendsto_nhds_unique hl (cutoff_limit hd hc)⟩
  · rintro ⟨rfl, rfl⟩
    exact cutoff_limit hd hc

end
end WeilF1.Geometry
