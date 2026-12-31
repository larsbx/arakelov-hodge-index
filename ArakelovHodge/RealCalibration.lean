import ArakelovHodge.Regularized

/-!
# N6. Independent real-place inputs

Use the two real fixed-point denominators of (39) in arXiv:2006.13771v1
and normalize the finite contact by the real local Gamma factor.
-/

open Real Filter Topology Set
namespace WeilF1.Geometry.Germ
noncomputable section

def realFactor (s : ℝ) := π ^ (-s / 2) * Gamma (s / 2)

def calibration := -2 * logDeriv realFactor 1

theorem calibration_eq : calibration = log (4 * π) + eulerMascheroniConstant := by
  let f := fun s : ℝ => π ^ (-s / 2)
  let g := fun s : ℝ => s / 2
  have hf : HasDerivAt f (log π * (-1 / 2) * f 1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).neg.div_const 2).const_rpow pi_pos
  have hg : HasDerivAt g (1 / 2) 1 := (hasDerivAt_id' (1 : ℝ)).div_const 2
  have hG : DifferentiableAt ℝ Gamma (g 1) := hasDerivAt_Gamma_one_half.differentiableAt
  have hp : 0 < f 1 := rpow_pos_of_pos pi_pos _
  have hq : (Gamma ∘ g) 1 ≠ 0 := (Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1 / 2)).ne'
  have h₁ : logDeriv f 1 = log π * (-1 / 2) := by
    rw [logDeriv_apply, hf.deriv, mul_div_cancel_right₀ _ hp.ne']
  have h₂ : logDeriv Gamma (g 1) = -(eulerMascheroniConstant + 2 * log 2) := by
    change logDeriv Gamma (1 / 2) = _
    rw [logDeriv_apply, hasDerivAt_Gamma_one_half.deriv, Gamma_one_half_eq]
    have hπ : 0 < √π := by positivity
    field_simp
    <;> ring
  change -2 * logDeriv (f * (Gamma ∘ g)) 1 = _
  rw [logDeriv_mul _ hp.ne' hq hf.differentiableAt (hG.comp 1 hg.differentiableAt),
    h₁, logDeriv_comp hG hg.differentiableAt, h₂, hg.deriv,
    log_mul (by norm_num) pi_pos.ne', show (4 : ℝ) = 2 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  ring

/-- Half-density times the mean inverse absolute fixed-point determinant
for the two lifts of the positive scale. -/
def jacobian (x : ℝ) :=
  exp (x / 2) / 2 * (1 / |1 - exp x| + 1 / |1 + exp x|)

theorem jacobian_eq {x : ℝ} (hx : 0 < x) :
    jacobian x = exp (x / 2) / (exp x - exp (-x)) := by
  have h := one_lt_exp_iff.mpr hx
  have hp := exp_pos x
  have h₁ : 0 < exp x - 1 := by linarith
  have h₂ : 0 < 1 + exp x := by positivity
  have e : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [jacobian, abs_of_neg (by linarith : 1 - exp x < 0), neg_sub, abs_of_pos h₂]
  have hden : exp x - exp (-x) = (exp x - 1) * (1 + exp x) / exp x := by
    rw [eq_div_iff hp.ne']
    linarith
  rw [hden]
  field_simp
  <;> ring

/-- The left action on the unit exponent has dilation 1+t. -/
def displacement (t : ℝ) := log (1 + t)

theorem displacement_limit : Tendsto displacement (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝 1) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (continuousAt_id (x := (0 : ℝ))).const_add 1)
    simpa using! h.log one_ne_zero
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact log_pos (lt_add_of_pos_right _ ht)

theorem displacement_counter {t : ℝ} (ht : 0 < t) :
    log (t / (2 + t)) = counter (displacement t) := by
  rw [counter, displacement, exp_neg, exp_log (by positivity)]
  congr 1
  have hp : 0 < 1 + (1 + t)⁻¹ := by positivity
  field_simp
  <;> ring

end
end WeilF1.Geometry.Germ
