import ArakelovHodge.ExplicitCut

/-!
# Removing real ceilings from the upper bound

An integer width cap suffices. The resulting size bound is intended
for termination, not as a recommended allocation.
-/

open Real Set MeasureTheory
namespace WeilF1.Geometry.Plane
noncomputable section

private theorem one_prime {b : ℝ} (hb : 0 < b) (p : Nat.Primes) :
    weilNonArchimedean p (window b) ≤ 2*b := by
  let k := ⌊b / log (p : ℕ)⌋₊
  have hl := period_pos p
  have hv : ∀ x, b < |x| → window b x = 0 :=
    fun x hx => by simp [window, not_le.mpr hx]
  have hz (j : ℕ) (hj : j ∉ Finset.range k) : naTerm p (window b) j = 0 := by
    apply naTerm_eq_zero p.2.one_lt hv
    have h : b / log (p : ℕ) < ↑(j+1 : ℕ) := by
      apply Nat.lt_of_floor_lt
      exact Nat.lt_succ_of_le (not_lt.mp (mt Finset.mem_range.mpr hj))
    push_cast at h
    exact (div_lt_iff₀ hl).mp h
  have hw (t : ℝ) : window b t ≤ 1 := by unfold window; split <;> norm_num
  have ht (j : ℕ) (_ : j ∈ Finset.range k) : naTerm p (window b) j ≤ 2 := by
    unfold naTerm
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (hw _) (hw _)) (exp_pos _).le)
    have he : exp (-(j+1) * log (p : ℕ) / 2) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]) hl.le)
        (by norm_num))
    linarith
  rw [weilNonArchimedean_eq, tsum_eq_sum hz]
  have hs := Finset.sum_le_card_nsmul _ _ _ ht
  rw [Finset.card_range, nsmul_eq_mul] at hs
  have hk : (k:ℝ) * log (p : ℕ) ≤ b :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_pos hb hl).le)
  linarith only [hk, mul_le_mul_of_nonneg_left hs hl.le]

private theorem exp_cap {b : ℝ} {N : ℕ} (h : b ≤ N) : exp b ≤ 3^N := by
  have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le N
  rw [← exp_nat_mul, mul_one] at he
  exact (exp_le_exp.mpr h).trans he

theorem budget_cap {b : ℝ} (hb : 0 < b) {N : ℕ} (h : b ≤ N) :
    budget b ≤ (3^N+1) * (2*(N:ℝ)) := by
  let T := Finset.range (3^N+1)
  let S := T.preimage (fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective.injOn
  have hs : S.card ≤ 3^N+1 := by
    have hh : S.card ≤ T.card := Finset.card_le_card_of_injOn (fun p => (p : ℕ))
      (fun _ hp => Finset.mem_preimage.mp hp) Subtype.val_injective.injOn
    simpa [T] using hh
  have hz (p : Nat.Primes) (hp : p ∉ S) : weilNonArchimedean p (window b) = 0 := by
    apply weilNonArchimedean_eq_zero p.2.one_lt
      (show ∀ x, b < |x| → window b x = 0 from fun x hx => by simp [window, not_le.mpr hx])
    have ht : 3^N < (p : ℕ) := Nat.succ_le_iff.mp (not_lt.mp fun hlt =>
      hp (Finset.mem_preimage.mpr (Finset.mem_range.mpr hlt)))
    rw [← exp_lt_exp, exp_log (by exact_mod_cast p.2.pos)]
    exact (exp_cap h).trans_lt (by exact_mod_cast ht)
  rw [budget, tsum_eq_sum hz]
  apply (Finset.sum_le_card_nsmul _ _ (2*b) (fun p _ => one_prime hb p)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast hs) (by linarith) (by positivity) (by positivity)

end

def stepCap (N : ℕ) : ℕ :=
  8 * 3^N * (9 + (3^N + 1) * (2*N) + 4*N*3^N)

theorem steps_le {b : ℝ} (hb : 0 < b) {N : ℕ} (h : b ≤ N) : steps b ≤ stepCap N := by
  have hi : (∫ x in Ioi (0:ℝ), ShortSupport.envelope x) = 4 := by
    unfold ShortSupport.envelope
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]
    norm_num
  have hl : log (4*π) + eulerMascheroniConstant ≤ 4 := by
    have ht := log_le_log (show 0 < 4*π by positivity)
      (show 4*π ≤ 2^4 by linarith [pi_lt_four])
    rw [log_pow] at ht
    norm_num at ht
    linarith [log_two_lt_d9, eulerMascheroniConstant_lt_two_thirds]
  have hw := mul_le_mul (show 4*b ≤ 4*(N:ℝ) by linarith)
    (exp_cap (show b/2 ≤ (N:ℝ) by linarith)) (exp_pos _).le (by positivity)
  let U : ℝ := 9 + (3^N+1)*(2*(N:ℝ)) + 4*N*3^N
  have hc : charge b ≤ U := by
    unfold charge U
    linarith only [hi, hl, hw, budget_cap hb h]
  have hp : 1/4 ≤ log (4/3) := by
    have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
    norm_num at hh
    exact hh
  have hu : 0 ≤ U := by unfold U; positivity
  unfold steps
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have he : (stepCap N : ℝ) = 8 * 3^N * U := by unfold stepCap U; push_cast; rfl
  rw [he, ← mul_assoc, ← mul_div_assoc, mul_one, div_mul_eq_mul_div]
  apply hc.trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (exp_cap h) hu,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 3^N*U by positivity)]

theorem integer_size {b : ℝ} (hb : 0 < b) {N : ℕ} (h : b ≤ N) :
    (explicitCut hb).size ≤ 3 ^ stepCap N :=
  (explicit_size hb).trans (Nat.pow_le_pow_right (by decide) (steps_le hb h))

end WeilF1.Geometry.Plane
