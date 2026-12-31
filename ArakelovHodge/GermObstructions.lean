import ArakelovHodge.GermTrace
import ArakelovHodge.ReturnTests

/-!
# N6. Two independent ambiguities

Changing the finite contact is visible on mixed tests even though every
choice descends. Keeping just the identity and prime-power equations loses
the continuous term even with the normalization fixed.
-/

open Real Filter Set Topology MeasureTheory
namespace WeilF1.Geometry.Germ
noncomputable section

theorem trace_shift (κ : ℝ) (h : Coeff) :
    trace κ (classOf h) = trace calibration (classOf h) + (κ - calibration) * h.val 0 := by
  rw [trace_class]
  exact (trace_limit κ h).limUnder_eq

/-- With fixed germ data, all finite contacts converge and descend. One
admissible pair distinguishes every choice of finite contact. -/
theorem detects_calibration :
    ∃ f g : T, Function.Injective (fun κ => trace κ (classOf (mixed f g))) := by
  obtain ⟨f, g, hp, _⟩ := localized 0 1 one_pos
  refine ⟨f, g, ?_⟩
  intro κ k h
  simp only [trace_shift κ, trace_shift k] at h
  have hn : (mixed f g).val 0 ≠ 0 := hp.ne'
  have he := mul_right_cancel₀ hn (add_left_cancel h)
  linarith

theorem calibration_iff (κ : ℝ) :
    (∀ f g, trace κ (classOf (mixed f g)) = B f g) ↔ κ = calibration := by
  constructor
  · obtain ⟨f, g, hi⟩ := detects_calibration
    intro h
    exact hi ((h f g).trans (trace_mixed f g).symm)
  · rintro rfl
    exact trace_mixed

private theorem positive_bulk (h : Coeff) (hz : h.val 0 = 0) (hn : ∀ x, 0 ≤ h.val x)
    {a : ℝ} (ha : 0 < a) (hp : 0 < h.val a) : 0 < weilArchimedean h.val := by
  rw [weilArchimedean_eq, hz, mul_zero, zero_add]
  have hs (x : ℝ) (hx : 0 < x) : 0 < exp x - exp (-x) :=
    sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have he (x : ℝ) : archTerm h.val x =
      (h.val x + h.val (-x)) * exp (x / 2) / (exp x - exp (-x)) := by
    rw [archTerm, hz, mul_zero, sub_zero]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] archTerm h.val := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [he]
    exact div_nonneg (mul_nonneg (add_nonneg (hn x) (hn (-x))) (exp_pos _).le) (hs x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnn
    (archTerm_integrableOn h.property.1 h.property.2)).mpr
  have ho : IsOpen ({x | 0 < h.val x} ∩ Ioi 0) :=
    (isOpen_lt continuous_const h.property.1.continuous).inter isOpen_Ioi
  apply lt_of_lt_of_le (ho.measure_pos volume ⟨a, hp, ha⟩)
  apply measure_mono
  rintro x ⟨hx, hpos⟩
  refine ⟨?_, hpos⟩
  change archTerm h.val x ≠ 0
  rw [he]
  exact (div_pos (mul_pos (add_pos_of_pos_of_nonneg hx (hn (-x))) (exp_pos _)) (hs x hpos)).ne'

/-- Every marked binomial at 1 and p^±j has zero coefficient on this
nonnegative compact C¹ example, yet its calibrated trace is positive. -/
theorem returns_insufficient :
    ∃ h : Coeff, folded h 0 = 0 ∧
      (∀ (p : Nat.Primes) (j : ℕ), folded h (((j : ℝ) + 1) * log (p : ℕ)) = 0) ∧
      0 < trace calibration (classOf h) := by
  let a := log 2 / 2
  have ha : 0 < a := half_pos (log_pos (by norm_num))
  obtain ⟨f, g, hp, hv⟩ := localized a (a / 4) (by positivity)
  let u := mixed f g
  let h : Coeff := ⟨fun x => u.val x * u.val x, u.property.1.mul u.property.1,
    u.property.2.mul_right⟩
  have hz : h.val 0 = 0 := by
    have he := hv 0 (by rw [zero_sub, abs_neg, abs_of_pos ha]; linarith)
    exact mul_eq_zero_of_left he _
  have hout (x : ℝ) (hx : 3*a/2 < |x|) : h.val x = 0 := by
    have hs := abs_add_le (x - a) a
    rw [sub_add_cancel, abs_of_pos ha] at hs
    exact mul_eq_zero_of_left (hv x (by linarith)) _
  have hl (p : Nat.Primes) : 3*a/2 < log (p : ℕ) := by
    have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have he : log 2 = 2*a := by unfold a; ring
    linarith [log_le_log (by norm_num) h2]
  refine ⟨h, by simp [folded, hz], ?_, ?_⟩
  · intro p j
    have ht : 3*a/2 < |((j : ℝ) + 1) * log (p : ℕ)| := by
      apply lt_of_lt_of_le _ (le_abs_self _)
      have hpos : 0 < log (p : ℕ) := by linarith [hl p]
      nlinarith [hl p, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hpos.le]
    rw [folded, hout _ ht, hout (-(((j : ℝ) + 1) * log (p : ℕ))) (by rw [abs_neg]; exact ht), add_zero]
  · have hn (p : Nat.Primes) : weilNonArchimedean p h.val = 0 :=
      weilNonArchimedean_eq_zero p.prop.one_lt hout (hl p)
    rw [trace_class, K]
    simp only [hn, tsum_zero, add_zero]
    exact positive_bulk h hz (fun _ => mul_self_nonneg _) ha (mul_pos hp hp)

end
end WeilF1.Geometry.Germ
