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
Independence is therefore *numerical independence*: no nontrivial combination
pairs to zero with every class. That is the usual meaning, with classes taken modulo
numerical equivalence. Strictness then follows from `radical`: on a complement where
the form is semidefinite, `D² = 0` forces `D` to pair to zero with everything.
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

/-- **Radical.** A class orthogonal to both rulings with `D² = 0` pairs to zero with
every class. -/
theorem radical {D : V} (h1 : A.B D A.F = 0) (h2 : A.B D A.F₂ = 0) (h0 : A.B D D = 0)
    (C : V) : A.B D C = 0 := by
  -- project `C` away from the rulings
  set w := C - A.B C A.F₂ • A.F - A.B C A.F • A.F₂
  have hw1 : A.B w A.F = 0 := by
    simp [w, A.FF, A.symm A.F₂ A.F, A.B_F_F₂]
  have hw2 : A.B w A.F₂ = 0 := by simp [w, A.B_F₂_F₂, A.B_F_F₂]
  have hDC : A.B D C = A.B D w := by
    simp [w, h1, h2]
  rw [hDC]
  set b := A.B D w; set c := A.B w w
  have hc : c ≤ 0 := A.hodge_rulings hw1 hw2
  -- `(D + t w)² = 2 t b + t² c ≤ 0` for every `t`
  have key : ∀ t : ℝ, 2 * t * b + t * t * c ≤ 0 := fun t => by
    have := A.hodge_rulings (D := D + t • w) (by simp [h1, hw1]) (by simp [h2, hw2])
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h0, A.symm w D] at this
    simp only [b, c]; linarith
  -- take `t = b / (1 − c)`: then `b² (2 + c/(1 − c)) / (1 − c) ≤ 0`, so `b = 0`
  have hpos : 0 < 1 - c := by linarith
  have := key (b / (1 - c))
  have h' : b * b * (2 * (1 - c) + c) ≤ 0 := by
    have e : 2 * (b / (1 - c)) * b + b / (1 - c) * (b / (1 - c)) * c
        = b * b * (2 * (1 - c) + c) / ((1 - c) * (1 - c)) := by field_simp
    rw [e] at this
    exact (div_nonpos_iff.mp this).elim (fun h => by nlinarith [h.2, mul_pos hpos hpos])
      (fun h => h.1)
  nlinarith [mul_self_nonneg b]

/-- Numerical independence: no nontrivial combination pairs to zero with every class. -/
def Indep {n : ℕ} (e : Fin n → V) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → ∃ C, A.B (∑ i, v i • e i) C ≠ 0

theorem Q_gram {n : ℕ} (e : Fin n → V) (v : Fin n → ℝ) :
    Q (SpecZNeg2.gram (fun x y => A.B x y) e) v = A.B (∑ i, v i • e i) (∑ i, v i • e i) := by
  simp only [Q, SpecZNeg2.gram, sum_eq_finsetSum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [A.symm (e j) (e i)]; ring

/-- **An Arakelov surface is an `F₁`-square over `ℝ`** (the core interface). -/
noncomputable def toF1Square : F1Square ℝ where
  Cl := V
  pair x y := A.B x y
  F₁ := A.F
  F₂ := A.F₂
  Indep := A.Indep
  hodge e horth hind v hv := by
    rw [A.Q_gram]
    set D := ∑ i, v i • e i
    have h1 : A.B D A.F = 0 := by simp [D, map_sum, fun i => (horth i).1]
    have h2 : A.B D A.F₂ = 0 := by simp [D, map_sum, fun i => (horth i).2]
    rcases (A.hodge_rulings h1 h2).lt_or_eq with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hv
      obtain ⟨C, hC⟩ := hind v (fun hv0 => hi (congrFun hv0 i))
      exact absurd (A.radical h1 h2 h C) hC

/-- The linear structure the core Weil and kernel theorems use. -/
noncomputable def toLinear : A.toF1Square.Linear where
  zero := (0 : V)
  add (a b : V) := a + b
  smul (r : ℝ) (a : V) := r • a
  pair_symm := A.symm
  pair_zero c := LinearMap.map_zero₂ A.B (c : V)
  pair_add a b c := LinearMap.map_add₂ A.B (a : V) b c
  pair_smul r a c := LinearMap.map_smul₂ A.B r (a : V) c
  F11 := A.FF
  F22 := A.B_F₂_F₂
  F12 := A.B_F_F₂
  indep_one (D : V) hD v hv := ⟨D, by
    have h0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    show A.B (∑ i, v i • D) D ≠ 0
    rw [Fin.sum_univ_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero h0 hD⟩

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
