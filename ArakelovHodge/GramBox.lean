import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A rational test for an entire matrix interval

The centre need not factor exactly. Charge both the factorization
discrepancy and the enclosure radius to a proposed diagonal reserve.
-/

open Matrix
namespace WeilF1.GramBox

variable {n m : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def cost (A E : Mat n) (B : Matrix (Fin m) (Fin n) ℚ) (d : Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  |A i j - (Bᵀ * B) i j - (diagonal d) i j| + E i j

def check (A E : Mat n) (B : Matrix (Fin m) (Fin n) ℚ) (d : Fin n → ℚ) : Bool :=
  decide ((∀ i : Fin n, decide (∀ j : Fin n, 0 ≤ E i j) = true) ∧ ∀ i : Fin n,
    (∑ j, cost A E B d i j) + (∑ j, cost A E B d j i) ≤ 2 * d i)

def Encloses (A E : Mat n) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, |M i j - A i j| ≤ E i j

private theorem reserve {D : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → Fin n → ℝ} {d : Fin n → ℝ}
    (he : ∀ i j, |D i j| ≤ w i j)
    (hd : ∀ i, (∑ j, w i j) + (∑ j, w j i) ≤ 2 * d i) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ ((D + diagonal d) *ᵥ x) := by
  have hb (i j : Fin n) :
      -(w i j * (x i ^ 2 + x j ^ 2)) ≤ 2 * (x i * (D i j * x j)) := by
    have h := abs_le.mp (he i j)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg (x i - x j)),
      mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg (x i + x j))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb i j))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i)))
  simp only [Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] at ht
  rw [Finset.sum_comm (f := fun i j => w i j * x j ^ 2)] at hs
  rw [add_mulVec, dotProduct_add]
  simp only [dotProduct, mulVec_diagonal]
  simp only [mulVec, dotProduct]
  simp_rw [show ∀ i, 2 * d i * x i ^ 2 = 2 * (x i * (d i * x i)) from fun i => by ring,
    ← Finset.mul_sum] at ht
  linarith only [hs, ht]

theorem sound {A E : Mat n} {B : Matrix (Fin m) (Fin n) ℚ} {d : Fin n → ℚ}
    (h : check A E B d = true) {M : Matrix (Fin n) (Fin n) ℝ}
    (hs : M.IsHermitian) (he : Encloses A E M) : M.PosSemidef := by
  let V : Matrix (Fin m) (Fin n) ℝ := B.map (fun r => (r : ℝ))
  let r : Fin n → ℝ := fun i => d i
  let D := M - Vᴴ * V - diagonal r
  let w := fun i j => (cost A E B d i j : ℝ)
  have hw (i j : Fin n) : |D i j| ≤ w i j := by
    have ht : (Vᴴ * V) i j = ((Bᵀ * B) i j : ℚ) := by
      simp [Matrix.mul_apply, V]
    have hr : diagonal r i j = (diagonal d i j : ℚ) := by
      by_cases h : i = j <;> simp [h, r]
    unfold D w cost
    rw [Matrix.sub_apply, Matrix.sub_apply, ht, hr]
    push_cast
    rw [show M i j - ↑((Bᵀ * B) i j) - ↑(diagonal d i j) =
      (↑(A i j) - ↑((Bᵀ * B) i j) - ↑(diagonal d i j)) + (M i j - ↑(A i j)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (he i j))
  have hd (i : Fin n) : (∑ j, w i j) + (∑ j, w j i) ≤ 2 * r i := by
    unfold check at h
    unfold w r
    exact_mod_cast (of_decide_eq_true h).2 i
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, fun x => ?_⟩
  have h₁ := (Matrix.posSemidef_conjTranspose_mul_self V).dotProduct_mulVec_nonneg x
  have h₂ := reserve hw hd x
  rw [star_trivial] at h₁ ⊢
  unfold D at h₂
  rw [sub_add_cancel, sub_mulVec, dotProduct_sub] at h₂
  exact h₁.trans (sub_nonneg.mp h₂)

end WeilF1.GramBox
