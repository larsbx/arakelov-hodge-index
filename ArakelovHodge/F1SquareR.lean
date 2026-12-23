import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# `F₁`-squares over `ℝ`

This is the real-valued, linear form of the `F1Square` interface in
`arithmetic-neg2-lattices`. It uses real numbers because Arakelov intersection numbers
are real: a finite place `p` contributes `log p`, and the place at infinity contributes
Green's-function values. The interface has a real vector space of classes, a symmetric
bilinear pairing, two isotropic rulings with `F₁·F₂ = 1`, and the Hodge index on their
orthogonal complement.

`F1SquareR.kernel_nonpos` is the Frobenius-kernel theorem: for any finite family of
classes, the projected kernel `Cᵢ·Cⱼ − (Cᵢ·F₁)(Cⱼ·F₂) − (Cᵢ·F₂)(Cⱼ·F₁)` is negative
semidefinite.
-/

open BigOperators

/-- An `F₁`-square over `ℝ`: rulings and the Hodge index. -/
structure F1SquareR (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : LinearMap.BilinForm ℝ V
  symm : ∀ x y, B x y = B y x
  F₁ : V
  F₂ : V
  F11 : B F₁ F₁ = 0
  F22 : B F₂ F₂ = 0
  F12 : B F₁ F₂ = 1
  /-- **Hodge index** on the orthogonal complement of the rulings. -/
  hodge : ∀ D, B D F₁ = 0 → B D F₂ = 0 → B D D ≤ 0

namespace F1SquareR
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : F1SquareR V)

/-- Projection away from the rulings: `C − (C·F₂)F₁ − (C·F₁)F₂`. -/
def proj (C : V) : V := C - S.B C S.F₂ • S.F₁ - S.B C S.F₁ • S.F₂

theorem proj_F₁ (C : V) : S.B (S.proj C) S.F₁ = 0 := by
  simp [proj, S.F11, S.symm S.F₂ S.F₁, S.F12]

theorem proj_F₂ (C : V) : S.B (S.proj C) S.F₂ = 0 := by
  simp [proj, S.F22, S.F12]

/-- The projected kernel. -/
def kernel (C D : V) : ℝ :=
  S.B C D - S.B C S.F₁ * S.B D S.F₂ - S.B C S.F₂ * S.B D S.F₁

theorem kernel_symm (C D : V) : S.kernel C D = S.kernel D C := by
  simp only [kernel, S.symm C D]; ring

theorem B_proj (C D : V) : S.B (S.proj C) (S.proj D) = S.kernel C D := by
  simp only [proj, kernel, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, S.F11, S.F22, S.F12, S.symm S.F₂ S.F₁, S.symm S.F₁ D, S.symm S.F₂ D]
  ring

/-- **Frobenius kernel.** For any classes `c`, e.g. `Δ, Γ_{λ₁}, …, Γ_{λ_k}`, the
projected kernel is negative semidefinite. -/
theorem kernel_nonpos {k : ℕ} (c : Fin k → V) (w : Fin k → ℝ) :
    ∑ i, ∑ j, w i * w j * S.kernel (c i) (c j) ≤ 0 := by
  set D := ∑ i, w i • S.proj (c i)
  have h1 : S.B D S.F₁ = 0 := by simp [D, map_sum, S.proj_F₁]
  have h2 : S.B D S.F₂ = 0 := by simp [D, map_sum, S.proj_F₂]
  have hD : S.B D D = ∑ i, ∑ j, w i * w j * S.kernel (c i) (c j) := by
    simp only [D, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      S.B_proj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [S.kernel_symm]; ring
  exact hD ▸ S.hodge D h1 h2

end F1SquareR
