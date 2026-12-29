import ArakelovHodge
open WeilF1 SpecZNeg2
-- `weilSpace` with the pairing negated: Weil positivity `B g g ≤ 0` no longer gives the
-- Hodge index. The same construction with `B` is accepted (`weilSpace`); this must fail.
noncomputable example (hK : ∀ g : T, B g g ≤ 0) : WeakF1 ℝ where
  Cl := T × ℝ × ℝ
  zero := 0
  add := (· + ·)
  smul r v := r • v
  pair v w := -B v.1 w.1 + (v.2.1 * w.2.2 + v.2.2 * w.2.1)
  pair_symm v w := by rw [B_symm]; ring
  pair_zero w := by simp [B_zero]
  pair_add u v w := by simp only [Prod.fst_add, Prod.snd_add, B_add]; ring
  pair_smul r v w := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, B_smul]; ring
  F₁ := (0, 1, 0)
  F₂ := (0, 0, 1)
  F11 := by simp [B_zero]
  F22 := by simp [B_zero]
  F12 := by simp [B_zero]
  hodge v h1 h2 := by
    simp only [B_symm v.1 0, B_zero] at h1 h2
    have ha : v.2.1 = 0 := by linarith
    have hb : v.2.2 = 0 := by linarith
    simp only [ha, hb]; linarith [hK v.1]
