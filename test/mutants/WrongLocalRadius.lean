import ArakelovHodge
open Real WeilF1
open scoped CompactlySupported Convolution
-- The prime 2 enters once `2a ≥ log 2`. The proof of `K_eq_weilArchimedean` with `log 3` in
-- place of `log 2` must fail (the step `log 3 ≤ log p` is false for `p = 2`).
example {a : ℝ} (ha : 2 * a < log 3) {f g : T} (hf : f ∈ suppSpace a) (hg : g ∈ suppSpace a) :
    B f g = weilArchimedean (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) := by
  have hR := conv_vanish hf hg
  have : ∀ p : Nat.Primes, weilNonArchimedean p
      (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) = 0 := fun p =>
    weilNonArchimedean_eq_zero p.2.one_lt hR (lt_of_lt_of_le ha
      (log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)))
  simp only [B, K, this, tsum_zero, add_zero]
