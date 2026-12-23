import ArakelovHodge.Arakelov
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unconditional instances

Both instances have genus 0, so the Faltings–Hriljac input is vacuous: the only class
orthogonal to everything is `0`. They show that the hypotheses of `ArakelovData` can be
met with genuine Arakelov numerics. Each instance is stated for every value `c` of the
section's self-intersection `O²`, which depends on the chosen metric at infinity.

* `projLine c`: `ℙ¹_ℤ`, with classes `F` and `O`.
* `blowup p c`: `ℙ¹_ℤ` blown up at a point of the fibre over `p` that is not on `O`.
  The fibre over `p` becomes `C₀ + C₁`, with `O` meeting `C₀` only. The exceptional
  curve has Arakelov self-intersection `C₁² = −log p`, which is a **real** number and
  irrational for prime `p`. So the instance is genuinely real-valued and could not be
  expressed in the `Rat`-valued `F1Square`. Zariski's lemma is used here, as
  `−log p < 0`.

The genus `≥ 1` case keeps Faltings–Hriljac and `ĥ ≥ 0` as hypotheses of `ArakelovData`.
-/

open BigOperators Matrix

namespace ArakelovData

/-- `ℙ¹_ℤ`: Gram matrix `[[0, 1], [1, c]]` on `(F, O)`. -/
noncomputable def projLine (c : ℝ) : ArakelovData (Fin 2 → ℝ) where
  B := Matrix.toBilin' !![0, 1; 1, c]
  symm x y := by simp [Matrix.toBilin'_apply, Fin.sum_univ_two]; ring
  F := ![1, 0]
  O := ![0, 1]
  FF := by simp [Matrix.toBilin'_apply, Fin.sum_univ_two]
  FO := by simp [Matrix.toBilin'_apply, Fin.sum_univ_two]
  m := 0
  e := Fin.elim0
  eF i := i.elim0
  eO i := i.elim0
  zariski a ha := absurd (funext fun i => i.elim0) ha
  NT _ := 0
  nt_nonneg _ := le_rfl
  faltingsHriljac D hF hO _ := by
    simp [Matrix.toBilin'_apply, Fin.sum_univ_two] at hF hO ⊢
    have h0 : D 0 = 0 := by rw [hF] at hO; linarith
    simp [hF, h0]

/-- `ℙ¹_ℤ` blown up at a point of the fibre over `p` off `O`: Gram matrix on
`(F, O, C₁)` is `[[0, 1, 0], [1, c, 0], [0, 0, −log p]]`. -/
noncomputable def blowup (p : ℕ) (hp : 1 < p) (c : ℝ) : ArakelovData (Fin 3 → ℝ) where
  B := Matrix.toBilin' !![0, 1, 0; 1, c, 0; 0, 0, -Real.log p]
  symm x y := by simp [Matrix.toBilin'_apply, Fin.sum_univ_three]; ring
  F := ![1, 0, 0]
  O := ![0, 1, 0]
  FF := by simp [Matrix.toBilin'_apply, Fin.sum_univ_three]
  FO := by simp [Matrix.toBilin'_apply, Fin.sum_univ_three]
  m := 1
  e _ := ![0, 0, 1]
  eF _ := by simp [Matrix.toBilin'_apply, Fin.sum_univ_three]
  eO _ := by simp [Matrix.toBilin'_apply, Fin.sum_univ_three]
  zariski a ha := by
    have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have ha0 : a 0 ≠ 0 := fun h => ha (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    have : 0 < a 0 * a 0 := mul_self_pos.mpr ha0
    simp [Matrix.toBilin'_apply, Fin.sum_univ_three]
    nlinarith
  NT _ := 0
  nt_nonneg _ := le_rfl
  faltingsHriljac D hF hO he := by
    have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have h2 := he 0
    simp [Matrix.toBilin'_apply, Fin.sum_univ_three] at hF hO h2 ⊢
    have h2' : D 2 = 0 := by
      rcases h2 with h | h | h | h
      · exact h
      · omega
      · omega
      · have : (0:ℝ) ≤ p := Nat.cast_nonneg p
        linarith
    have h0 : D 0 = 0 := by rw [hF] at hO; linarith
    simp [hF, h0, h2']

/-- `ℙ¹_ℤ` is an `F₁`-square over `ℝ`. -/
noncomputable def projLine_F1SquareR (c : ℝ) : F1SquareR (Fin 2 → ℝ) := (projLine c).toF1SquareR

/-- The blow-up is an `F₁`-square over `ℝ`. -/
noncomputable def blowup_F1SquareR (p : ℕ) (hp : 1 < p) (c : ℝ) : F1SquareR (Fin 3 → ℝ) :=
  (blowup p hp c).toF1SquareR

/-- The Frobenius-kernel theorem holds on the blow-up, unconditionally. -/
theorem blowup_kernel_nonpos (p : ℕ) (hp : 1 < p) (c : ℝ) {k : ℕ} (C : Fin k → Fin 3 → ℝ)
    (w : Fin k → ℝ) :
    ∑ i, ∑ j, w i * w j * (blowup_F1SquareR p hp c).kernel (C i) (C j) ≤ 0 :=
  (blowup_F1SquareR p hp c).kernel_nonpos C w

end ArakelovData
