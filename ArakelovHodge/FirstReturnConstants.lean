import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Rational constants at the widest first-return strip

The Archimedean comparison uses a midpoint harmonic bound for the
Euler–Mascheroni constant. The first prime's two shifts are confined
to rational edge intervals.
-/

open Real Filter Finset
open scoped Topology

namespace WeilF1.FirstReturnConstants

private theorem midpoint_bound (n : ℕ) :
    eulerMascheroniConstant ≤ (harmonic n : ℝ) - log ((n : ℝ) + 1/2) := by
  let g := fun k : ℕ => (harmonic k : ℝ) - log ((k : ℝ) + 1/2)
  have hmono : Antitone g := by
    apply antitone_nat_of_succ_le
    intro k
    let x : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
    have hx : 0 ≤ x := (div_pos zero_lt_one hd).le
    have hx1 : x < 1 := (div_lt_one hd).mpr (by linarith)
    have he : (1 + x) / (1 - x) = ((k : ℝ) + 1 + 1/2) / ((k : ℝ) + 1/2) := by
      apply (div_eq_div_iff (sub_pos.mpr hx1).ne' (by positivity)).mpr
      have hm : (2 * ((k : ℝ) + 1)) * x = 1 := by
        dsimp only [x]
        exact mul_one_div_cancel hd.ne'
      nlinarith only [hm]
    have h := sum_range_le_log_div hx hx1 1
    rw [he, log_div (by positivity) (by positivity)] at h
    norm_num at h
    simp only [g, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one]
    have hx' : 2 * x = ((k : ℝ) + 1)⁻¹ := by
      dsimp only [x]
      field_simp
    linarith
  have ht₀ : Tendsto (fun k : ℕ => (k : ℝ) + 1/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht₁ := (tendsto_log_comp_add_sub_log (1/2)).comp ht₀
  change Tendsto (fun k : ℕ => log (((k : ℝ) + 1/2) + 1/2) -
    log ((k : ℝ) + 1/2)) atTop (𝓝 0) at ht₁
  simp_rw [show ∀ t : ℝ, t + 1/2 + 1/2 = t + 1 from fun _ => by ring] at ht₁
  have ht : Tendsto g atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [g, add_zero,
      show ∀ a b c : ℝ, a - b + (b - c) = a - c from fun _ _ _ => by ring]
      using tendsto_harmonic_sub_log_add_one.add ht₁
  exact hmono.le_of_tendsto ht n

theorem gamma_upper : eulerMascheroniConstant < 0.57726 := by
  have h := midpoint_bound 32
  have h32 : (harmonic 32 : ℝ) = 586061125622639 / 144403552893600 := by
    have hr : harmonic 32 = 586061125622639 / 144403552893600 := by
      decide +kernel
    rw [hr]
    norm_num
  norm_num only [Nat.cast_ofNat] at h
  rw [h32, show (65/2 : ℝ) = 2^5 * ((1 + 1/129) / (1 - 1/129)) by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hsmall' : (1 : ℝ) / 129 ≤ 1/2 * log ((1 + 1/129) / (1 - 1/129)) := by
    have hb := sum_range_le_log_div (x := 1/129) (by norm_num) (by norm_num) 1
    simpa using hb
  linarith only [h, hsmall', log_two_gt_d9]

theorem log_pi_width_upper : log (π * (7/10)) < 0.78806 := by
  let x : ℝ := ((3.141593 : ℝ)*(7/10)-1)/((3.141593 : ℝ)*(7/10)+1)
  have h := log_div_le_sum_range_add (x := x) (by norm_num [x]) (by norm_num [x]) 12
  have hu : 2 * ((∑ i ∈ range 12, x ^ (2 * i + 1) / (2 * i + 1)) +
      x ^ (2 * 12 + 1) / (1 - x ^ 2)) < (0.78806 : ℝ) := by
    norm_num [x, Finset.sum_range_succ]
  have he : (1+x)/(1-x) = (3.141593 : ℝ)*(7/10) := by norm_num [x]
  rw [he] at h
  have hm := log_le_log (show 0 < π*(7/10) by positivity)
    (mul_le_mul_of_nonneg_right pi_lt_d6.le (by norm_num : (0:ℝ) ≤ 7/10))
  linarith

theorem baseline :
    (-1.3655 : ℝ) + (7/10) * (1/1000000) ≤ -log (π * (7/10)) - eulerMascheroniConstant := by
  linarith only [gamma_upper, log_pi_width_upper]

theorem edge_start : (7/10 : ℝ) - log 2 < 7/1000 := by
  linarith only [log_two_gt_d9]

theorem prime_coefficient : log 2 * exp (-log 2 / 2) ≤ 491/1000 := by
  have he : exp (-log 2 / 2) = (√(2 : ℝ))⁻¹ := by
    rw [show -log (2 : ℝ) / 2 = -(log 2 / 2) by ring, exp_neg,
      ← log_sqrt (by norm_num : (0:ℝ) ≤ 2), exp_log (by positivity)]
  rw [he, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hs : (1.4142 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  linarith only [log_two_lt_d9, hs]

/-- The positive polynomial terms lower-bound the logarithmic edge potential. -/
theorem log_potential_lower {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    (∑ j ∈ range n, z ^ (2 * (j + 1)) / (2 * (j + 1))) ≤ -log (1 - z^2) / 2 := by
  have hx : |z^2| < 1 := by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg z]
  have h := hasSum_pow_div_log_of_abs_lt_one hx
  have hl := Summable.sum_le_tsum (s := range n)
    (fun _ _ => div_nonneg (pow_nonneg (sq_nonneg z) _) (by positivity)) h.summable
  rw [h.tsum_eq] at hl
  simp_rw [pow_mul]
  calc
    _ = (∑ j ∈ range n, (z^2)^(j+1) / (j+1)) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hl (by norm_num)

end WeilF1.FirstReturnConstants
