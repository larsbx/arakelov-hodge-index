import ArakelovHodge.Arakelov
import SpecZNeg2

/-!
# Arakelov data as the core `F1Square ℝ`

`toF1Square` makes `ArakelovData` an instance of `SpecZNeg2.F1Square ℝ`, the
interface of `Spec ℤ ×_{𝔽₁} Spec ℤ` from
[arithmetic-neg2-lattices](https://github.com/larsbx/arithmetic-neg2-lattices).
`toLinear` adds the linear structure, `F1Square.Linear`, that the core repository's
Weil and Frobenius-kernel theorems use.

The core interface asks for a **strict** Hodge index, `NegDef`, on "independent"
families. The Arakelov inputs give only `D² ≤ 0`, because `ĥ ≥ 0` is not strict.
`toWeak` packages the data as the core `WeakF1 ℝ` (a bilinear intersection space with
rulings and the weak Hodge index). The core then supplies everything else:
- numerical independence: no nontrivial combination pairs to zero with every class;
- the radical argument that makes the Hodge index strict;
- `WeakF1.toF1Square` and `WeakF1.toLinear`.

Nothing of that is re-proved here (proof ladder N2).
-/

open BigOperators SpecZNeg2

/-- Core's recursive `sum` is Mathlib's `∑`. -/
theorem SpecZNeg2.sum_eq_finsetSum (n : ℕ) (f : Fin n → ℝ) : sum n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih, Fin.sum_univ_castSucc]

namespace ArakelovData
variable {V : Type} [AddCommGroup V] [Module ℝ V] (A : ArakelovData V)

theorem B_F₂_F₂ : A.B A.F₂ A.F₂ = 0 := by
  simp [F₂, A.FF, A.symm A.O A.F, A.FO]; ring

theorem B_F_F₂ : A.B A.F A.F₂ = 1 := by simp [F₂, A.FF, A.FO]

theorem B_O_of_F₂ {D : V} (h1 : A.B D A.F = 0) (h2 : A.B D A.F₂ = 0) : A.B D A.O = 0 := by
  simpa [F₂, h1] using h2

/-- The Hodge index in terms of the two rulings. -/
theorem hodge_rulings {D : V} (h1 : A.B D A.F = 0) (h2 : A.B D A.F₂ = 0) : A.B D D ≤ 0 :=
  A.hodge D h1 (A.B_O_of_F₂ h1 h2)

/-- **The Arakelov data as a core weak-Hodge space** `WeakF1 ℝ`. -/
noncomputable def toWeak : WeakF1 ℝ where
  Cl := V
  zero := 0
  add a b := a + b
  smul r a := r • a
  pair x y := A.B x y
  pair_symm := A.symm
  pair_zero c := LinearMap.map_zero₂ A.B c
  pair_add a b c := LinearMap.map_add₂ A.B a b c
  pair_smul r a c := LinearMap.map_smul₂ A.B r a c
  F₁ := A.F
  F₂ := A.F₂
  F11 := A.FF
  F22 := A.B_F₂_F₂
  F12 := A.B_F_F₂
  hodge _ := A.hodge_rulings

/-- **An Arakelov surface is an `F₁`-square over `ℝ`** (the core interface). -/
noncomputable abbrev toF1Square : F1Square ℝ := A.toWeak.toF1Square

/-- The linear structure the core Weil and kernel theorems use. -/
noncomputable abbrev toLinear : A.toF1Square.Linear := A.toWeak.toLinear

/-- **Frobenius kernel** on an Arakelov surface, from the core theorem. -/
theorem kernel_negSemiDef {k : ℕ} (c : Fin k → V) :
    NegSemiDef (proj (SpecZNeg2.gram A.toF1Square.pair (F1Square.Linear.fam c))) :=
  A.toLinear.kernel_negSemiDef c

/-- **Weil's bound** for any `Δ, Γ` with Weil's numerics on an Arakelov surface, from
the core theorem. -/
theorem weil_bound {Δ Γ : V} {q g N : ℝ} (hg : 0 ≤ g)
    (hΔ1 : A.B Δ A.F = 1) (hΔ2 : A.B Δ A.F₂ = 1) (hΓ1 : A.B Γ A.F = q) (hΓ2 : A.B Γ A.F₂ = 1)
    (hΔΔ : A.B Δ Δ = 2 - 2 * g) (hΓΓ : A.B Γ Γ = q * (2 - 2 * g)) (hΔΓ : A.B Δ Γ = N) :
    (N - q - 1) * (N - q - 1) ≤ 4 * g * g * q :=
  A.toLinear.weil_bound (S := A.toF1Square) hg hΔ1 hΔ2 hΓ1 hΓ2 hΔΔ hΓΓ hΔΓ

end ArakelovData
