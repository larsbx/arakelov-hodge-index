import ArakelovHodge.F1SquareR
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The arithmetic Hodge index from its three inputs

Let `X → Spec ℤ` be a regular arithmetic surface with a section `O`. The space `V` is
the Arakelov divisor classes tensored with `ℝ`, and `B` is the Arakelov intersection
pairing. `ArakelovData` records the data that the proof of the Hodge index
(Faltings 1984, Hriljac 1985) uses:

* **Fibre and section:** `F` and `O`, with `F² = 0` and `F·O = 1`.
* **Vertical components disjoint from `O`:** `e₁, …, e_m`. Their intersection matrix
  is negative definite. This is **Zariski's lemma**: fibre by fibre, it is
  `negDef_drop0` in `arithmetic-neg2-lattices`, with each entry weighted by `log p`.
* **Faltings–Hriljac:** for `D` orthogonal to `F`, `O` and every `eᵢ`,
  `D² = −2 ĥ(D)`, where `ĥ ≥ 0` is the Néron–Tate height.

Zariski's lemma is a hypothesis here, but at each prime it is proved in core Lean in
the companion repository. **Faltings–Hriljac** and **`ĥ ≥ 0`** are hypotheses because
Mathlib has neither Arakelov theory nor Néron–Tate heights.

`ArakelovData.hodge` proves the Hodge index: if `D ⊥ F` and `D ⊥ O`, then `D² ≤ 0`.
The proof solves for the vertical correction `Φ(D) = ∑ aᵢ eᵢ` that makes `D − Φ(D)`
orthogonal to every `eᵢ`. That linear system is solvable because the Zariski matrix is
definite, hence invertible. Then `D² = (D − Φ)² + Φ² ≤ 0`.
`ArakelovData.toF1SquareR` turns this into an `F₁`-square over `ℝ` with rulings `F`
and `O − (O²/2)F`.
-/

open BigOperators

structure ArakelovData (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : LinearMap.BilinForm ℝ V
  symm : ∀ x y, B x y = B y x
  /-- the fibre class -/
  F : V
  /-- the section -/
  O : V
  FF : B F F = 0
  FO : B F O = 1
  /-- vertical components disjoint from `O` -/
  m : ℕ
  e : Fin m → V
  eF : ∀ i, B (e i) F = 0
  eO : ∀ i, B (e i) O = 0
  /-- **Zariski**: the vertical intersection matrix is negative definite. -/
  zariski : ∀ a : Fin m → ℝ, a ≠ 0 → ∑ i, ∑ j, a i * a j * B (e i) (e j) < 0
  /-- the Néron–Tate height of the generic fibre of a class -/
  NT : V → ℝ
  /-- **hypothesis**: `ĥ ≥ 0` -/
  nt_nonneg : ∀ D, 0 ≤ NT D
  /-- **hypothesis (Faltings–Hriljac)**: on classes orthogonal to `F`, `O` and the
  vertical components, `D² = −2 ĥ(D)`. -/
  faltingsHriljac : ∀ D, B D F = 0 → B D O = 0 → (∀ i, B D (e i) = 0) → B D D = -2 * NT D

namespace ArakelovData
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (A : ArakelovData V)

/-- The vertical Gram matrix. -/
def gram : Matrix (Fin A.m) (Fin A.m) ℝ := fun i j => A.B (A.e i) (A.e j)

theorem gram_quad (a : Fin A.m → ℝ) :
    A.B (∑ i, a i • A.e i) (∑ i, a i • A.e i) = ∑ i, ∑ j, a i * a j * A.B (A.e i) (A.e j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [A.symm (A.e j) (A.e i)]; ring

theorem vert_nonpos (a : Fin A.m → ℝ) :
    A.B (∑ i, a i • A.e i) (∑ i, a i • A.e i) ≤ 0 := by
  rw [gram_quad]
  by_cases ha : a = 0
  · simp [ha]
  · exact (A.zariski a ha).le

/-- Zariski ⇒ the vertical Gram matrix is invertible: every right-hand side is solvable. -/
theorem gram_surjective : Function.Surjective (Matrix.mulVecLin A.gram) := by
  rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra hne
  have hq := A.zariski a hne
  have : ∑ i, ∑ j, a i * a j * A.B (A.e i) (A.e j) = ∑ i, a i * (A.gram.mulVec a) i := by
    simp only [Matrix.mulVec, dotProduct, gram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, show A.gram.mulVec a = 0 from ha] at hq
  simp at hq

/-- **Vertical correction** `Φ(D)`: `D − Φ(D)` is orthogonal to every vertical component. -/
theorem exists_correction (D : V) :
    ∃ a : Fin A.m → ℝ, ∀ j, A.B (D - ∑ i, a i • A.e i) (A.e j) = 0 := by
  obtain ⟨a, ha⟩ := A.gram_surjective (fun j => A.B D (A.e j))
  refine ⟨a, fun j => ?_⟩
  have hj := congrFun ha j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, gram] at hj
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [← hj]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => by rw [A.symm (A.e i)]; ring)

/-- **Arithmetic Hodge index** (Faltings–Hriljac): `D ⊥ F, O ⇒ D² ≤ 0`. -/
theorem hodge (D : V) (hF : A.B D A.F = 0) (hO : A.B D A.O = 0) : A.B D D ≤ 0 := by
  obtain ⟨a, ha⟩ := A.exists_correction D
  set v := ∑ i, a i • A.e i
  set h := D - v
  have hvF : A.B v A.F = 0 := by simp [v, map_sum, A.eF]
  have hvO : A.B v A.O = 0 := by simp [v, map_sum, A.eO]
  have hhv : A.B h v = 0 := by simp [v, map_sum, ha]
  have hh : A.B h h ≤ 0 := by
    rw [A.faltingsHriljac h (by simp [h, hF, hvF]) (by simp [h, hO, hvO]) ha]
    nlinarith [A.nt_nonneg h]
  have hvh : A.B v h = 0 := by rw [A.symm]; exact hhv
  have : A.B D D = A.B h h + A.B v v := by
    have hD : D = h + v := by simp [h]
    rw [hD]; simp only [map_add, LinearMap.add_apply, hhv, hvh]; ring
  rw [this]; linarith [A.vert_nonpos a]

/-- The isotropic second ruling `O − (O²/2)F`. -/
noncomputable def F₂ : V := A.O - (A.B A.O A.O / 2) • A.F

/-- **An Arakelov surface is an `F₁`-square over `ℝ`.** -/
noncomputable def toF1SquareR : F1SquareR V where
  B := A.B
  symm := A.symm
  F₁ := A.F
  F₂ := A.F₂
  F11 := A.FF
  F22 := by simp [F₂, A.FF, A.symm A.O A.F, A.FO]; ring
  F12 := by simp [F₂, A.FF, A.FO]
  hodge D h1 h2 := A.hodge D h1 (by
    simpa [F₂, h1] using h2)

end ArakelovData
