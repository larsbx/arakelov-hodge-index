import ArakelovHodge.WeilEquivalence

/-!
# A local upper bound for the signed Weil distribution

A function with its maximum at zero, supported in a sufficiently short
interval, satisfies K(u) ≤ -u(0). No moment or positivity criterion is used.
-/

open Real Set MeasureTheory
open scoped ContDiff

namespace WeilF1.ShortSupport
noncomputable section

def envelope (x : ℝ) := 2 * exp (-(1/2) * x)

theorem envelope_int : IntegrableOn envelope (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1/2)).const_mul 2

private theorem upper {u : ℝ → ℝ} (hu : ∀ y, u y ≤ u 0) (h0 : 0 ≤ u 0)
    {x : ℝ} (hx : 0 < x) : archTerm u x ≤ u 0 * envelope x := by
  have hd : 0 < exp x - exp (-x) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have h1 : exp (-x / 2) * exp (x / 2) = 1 := by
    rw [← exp_add, show -x / 2 + x / 2 = 0 by ring, exp_zero]
  have h2 : exp (-x / 2) * exp x = exp (x / 2) := by rw [← exp_add]; ring_nf
  have h3 : exp (-x / 2) * exp (-x) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]; linarith
  rw [archTerm, envelope, div_le_iff₀ hd, show -(1/2) * x = -x / 2 by ring]
  calc
    _ ≤ (u 0 + u 0 - 2 * exp (-x / 2) * u 0) * exp (x / 2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub (add_le_add (hu x) (hu (-x))) le_rfl) (exp_pos _).le
    _ ≤ _ := by
      rw [show u 0 * (2 * exp (-x / 2)) * (exp x - exp (-x)) =
        2 * u 0 * (exp (-x / 2) * exp x - exp (-x / 2) * exp (-x)) by ring, h2]
      linarith only [mul_le_mul_of_nonneg_left h3 h0, congrArg (fun z => u 0 * z) h1]

private theorem tail {u : ℝ → ℝ} (h0 : 0 ≤ u 0) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hp : u x = 0) (hn : u (-x) = 0) :
    u 0 / exp 1 * x⁻¹ ≤ u 0 * envelope x - archTerm u x := by
  have hd : 0 < exp x - exp (-x) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have he : exp (-2 * x) * exp x = exp (-x) := by rw [← exp_add]; ring_nf
  have hb : exp x - exp (-x) ≤ 2 * (exp 1 * x) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-2*x)) (exp_pos x).le
    rw [he] at h
    linarith only [h, mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx1) hx.le]
  have hid : archTerm u x = -(2 * u 0 / (exp x - exp (-x))) := by
    rw [archTerm, hp, hn, ← neg_div]
    have hh : exp (-x / 2) * exp (x / 2) = 1 := by
      rw [← exp_add, show -x / 2 + x / 2 = 0 by ring, exp_zero]
    congr 1
    linear_combination -2 * u 0 * hh
  rw [hid, sub_neg_eq_add, ← div_eq_mul_inv, div_div]
  apply le_add_of_nonneg_of_le (by unfold envelope; positivity)
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith only [mul_le_mul_of_nonneg_left hb h0]

def threshold := (log (4 * π) + eulerMascheroniConstant +
  (∫ x in Ioi (0 : ℝ), envelope x) + 1) * exp 1

/-- A gap in the support gives a logarithmic gain even when the
function is nonzero beyond the gap. -/
theorem annulus {u : ℝ → ℝ} {R L : ℝ} (hr : 0 < R) (hr1 : R ≤ L) (hl : L ≤ 1)
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hu : ∀ x, u x ≤ u 0) (h0 : 0 ≤ u 0)
    (hs : ∀ x, |x| ∈ Ioc R L → u x = 0) :
    weilArchimedean u ≤
      (log (4 * π) + eulerMascheroniConstant + (∫ x in Ioi (0 : ℝ), envelope x)) * u 0 -
      u 0 / exp 1 * (log L - log R) := by
  let d := fun x => u 0 * envelope x - archTerm u x
  have hi := archTerm_integrableOn hd hc
  have he := envelope_int.const_mul (u 0)
  have di : IntegrableOn d (Ioi 0) := he.sub hi
  have ds : Ioc R L ⊆ Ioi (0 : ℝ) := fun _ h => hr.trans h.1
  have dn : 0 ≤ᵐ[volume.restrict (Ioi 0)] d :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun _ hx => sub_nonneg.mpr (upper hu h0 hx))
  have hb : u 0 / exp 1 * (log L - log R) ≤ ∫ x in Ioi (0 : ℝ), d x := by
    have ii : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc R L) := by
      have cont : ContinuousOn (fun x : ℝ => x⁻¹) (Icc R L) :=
        continuousOn_id.inv₀ (fun x hx => ne_of_gt (lt_of_lt_of_le hr hx.1))
      exact (cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc
      _ = ∫ x in Ioc R L, u 0 / exp 1 * x⁻¹ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hr1,
          integral_inv_of_pos hr (hr.trans_le hr1), log_div (hr.trans_le hr1).ne' hr.ne']
      _ ≤ ∫ x in Ioc R L, d x := by
        apply setIntegral_mono_on (ii.const_mul _) (di.mono_set ds) measurableSet_Ioc
        intro x hx
        have hx0 : 0 < x := hr.trans hx.1
        exact tail h0 hx0 (hx.2.trans hl) (hs _ (by rw [abs_of_pos hx0]; exact hx))
          (hs _ (by rw [abs_neg, abs_of_pos hx0]; exact hx))
      _ ≤ _ := setIntegral_mono_set di dn (Filter.Eventually.of_forall ds)
  unfold d at hb
  rw [integral_sub he hi, integral_const_mul] at hb
  rw [weilArchimedean_eq]
  linarith only [hb]

theorem estimate {u : ℝ → ℝ} {R : ℝ} (hr : 0 < R) (hr1 : R ≤ 1)
    (hp : R < log 2) (ht : threshold ≤ -log R)
    (hd : ContDiff ℝ 1 u) (hu : ∀ x, u x ≤ u 0) (h0 : 0 ≤ u 0)
    (hs : ∀ x, R < |x| → u x = 0) : K u ≤ -u 0 := by
  have hc : HasCompactSupport u := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) (fun x hx => hs x ?_)
    exact lt_of_not_ge fun h => hx (abs_le.mp h)
  have hz : ∀ p : Nat.Primes, weilNonArchimedean p u = 0 := by
    intro p
    apply weilNonArchimedean_eq_zero p.2.one_lt hs
    exact hp.trans_le (log_le_log (by norm_num) (by exact_mod_cast p.2.two_le))
  have hb := annulus hr hr1 le_rfl hd hc hu h0 (fun x hx => hs x hx.1)
  rw [log_one, zero_sub] at hb
  simp only [K, hz, tsum_zero, add_zero]
  have hcst := mul_le_mul_of_nonneg_left ht (show 0 ≤ u 0 / exp 1 by positivity)
  unfold threshold at hcst
  rw [mul_comm (_ + 1) (exp 1), ← mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne'] at hcst
  linarith only [hb, hcst]

end
end WeilF1.ShortSupport
