import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial responses to the logarithmic energy

The singular mixed response of a monomial is a polynomial. This gives
exact cancellation against higher moment kernels.
-/

open MeasureTheory Set
open scoped Interval

namespace WeilF1.LogarithmicMoments

noncomputable section

private def quotient (n : ℕ) (t s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, s ^ j * t ^ (n - 1 - j)

private theorem left_quotient (n : ℕ) {s t : ℝ} (h : s < t) :
    (t ^ n - s ^ n) / |t - s| = quotient n t s := by
  rw [abs_of_pos (sub_pos.mpr h), div_eq_iff (sub_ne_zero.mpr h.ne')]
  unfold quotient
  rw [mul_comm _ (t - s), ← neg_sub s t, neg_mul, mul_comm, geom_sum₂_mul]
  ring

private theorem right_quotient (n : ℕ) {s t : ℝ} (h : t < s) :
    (t ^ n - s ^ n) / |t - s| = -quotient n t s := by
  rw [abs_of_neg (sub_neg.mpr h), neg_sub, div_eq_iff (sub_ne_zero.mpr h.ne')]
  unfold quotient
  rw [neg_mul, geom_sum₂_mul]
  ring

private theorem quotient_continuous (n : ℕ) (t : ℝ) :
    Continuous (quotient n t) := by
  unfold quotient
  exact continuous_finsetSum _ fun j _ => (continuous_id.pow j).mul continuous_const

private theorem integral_quotient (n : ℕ) (t a b : ℝ) :
    (∫ s in a..b, quotient n t s) =
      ∑ j ∈ Finset.range n, t ^ (n - 1 - j) * ((b ^ (j + 1) - a ^ (j + 1)) / (j + 1)) := by
  unfold quotient
  simp_rw [show ∀ j (s : ℝ), s ^ j * t ^ (n - 1 - j) = t ^ (n - 1 - j) * s ^ j from
    fun _ _ => mul_comm _ _]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  · intro j _
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

/-- The singular kernel preserves the degree of each monomial. The
coefficient of the top power is twice the corresponding harmonic sum. -/
theorem monomial_response (n : ℕ) {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    (∫ s in a..b, (t ^ n - s ^ n) / |t - s|) =
      ∑ j ∈ Finset.range n, t ^ (n - 1 - j) *
        ((2 * t ^ (j + 1) - a ^ (j + 1) - b ^ (j + 1)) / (j + 1)) := by
  let f := fun s : ℝ => (t ^ n - s ^ n) / |t - s|
  have h₁ : quotient n t =ᵐ[volume.restrict (Ι a t)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc,
      ae_restrict_of_ae (μ := volume) (ae_iff.mpr (by simpa using (measure_singleton (μ := (volume : Measure ℝ)) t)))] with s hs hst
    rw [uIoc_of_le hat] at hs
    exact (left_quotient n (lt_of_le_of_ne hs.2 (by exact hst))).symm
  have h₂ : (fun s => -quotient n t s) =ᵐ[volume.restrict (Ι t b)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with s hs
    rw [uIoc_of_le htb] at hs
    exact (right_quotient n hs.1).symm
  change (∫ s in a..b, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((quotient_continuous n t).intervalIntegrable a t |>.congr_ae h₁)
    ((quotient_continuous n t).neg.intervalIntegrable t b |>.congr_ae h₂),
    ← intervalIntegral.integral_congr_ae_restrict h₁,
    ← intervalIntegral.integral_congr_ae_restrict h₂,
    intervalIntegral.integral_neg, integral_quotient, integral_quotient,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end

end WeilF1.LogarithmicMoments
