import ArakelovHodge
-- Zariski with the wrong sign: an exceptional curve with C₁² = +log p is not negative
-- definite. The same proof with −log p is accepted (`ArakelovData.blowup`); this must fail.
example (p : ℕ) (hp : 1 < p) (a : ℝ) (ha : a ≠ 0) : a * a * Real.log p < 0 := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have : 0 < a * a := mul_self_pos.mpr ha
  nlinarith
