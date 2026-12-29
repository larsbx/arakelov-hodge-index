import ArakelovHodge.WeilCriterion
import SpecZNeg2.WeakHodge

/-!
# Conditional Weil positivity from the projected intersection kernel

The weak-Hodge constructor supplies the linear structure used by the core kernel
theorem. Geometric realization and the classical Weil criterion are explicit inputs.
-/

open SpecZNeg2

namespace ArakelovHodge.Weil

/-- A single assignment of classes must realize the negative Weil pairing, entry by
entry, for every finite family of admissible tests. Projection removes both rulings. -/
def ProjectedRealization (S : F1Square ℝ) (Γ : WeilTest → S.Cl) : Prop :=
  ∀ (n : ℕ) (f : Fin n → WeilTest) (i j : Fin n),
    proj (SpecZNeg2.gram S.pair (F1Square.Linear.fam (Γ ∘ f))) i j =
      -W (correlation (f i) (f j))

/-- The real Weil pairing is positive semidefinite on each finite family. -/
theorem finite_positivity {S : F1Square ℝ} (L : S.Linear) {Γ : WeilTest → S.Cl}
    (realization : ProjectedRealization S Γ) {n : ℕ} (f : Fin n → WeilTest)
    (a : Fin n → ℝ) :
    0 ≤ Q (fun i j => W (correlation (f i) (f j))) a := by
  have sum_neg (g : Fin n → ℝ) : sum n (fun i => -g i) = -sum n g := by
    simpa only [neg_one_mul] using sum_mul_left n (-1 : ℝ) g
  have h := L.kernel_negSemiDef (Γ ∘ f) a
  apply neg_nonpos.mp
  simpa only [Q, realization n f, neg_mul, sum_neg] using h

/-- Every admissible test appears in a singleton family with coefficient `1`. -/
theorem functional_positivity {S : F1Square ℝ} (L : S.Linear) {Γ : WeilTest → S.Cl}
    (realization : ProjectedRealization S Γ) (f : WeilTest) :
    0 ≤ W (correlation f f) := by
  simpa [Q, SpecZNeg2.sum] using
    finite_positivity L realization (fun _ : Fin 1 => f) (fun _ => 1)

/-- The classical criterion turns functional positivity into Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_realization {S : F1Square ℝ} (L : S.Linear)
    {Γ : WeilTest → S.Cl} (realization : ProjectedRealization S Γ)
    (criterion : WeilCriterion) : RiemannHypothesis :=
  Iff.mpr criterion (functional_positivity L realization)

/-- The N2 constructor supplies the strict square and linear structure from weak Hodge data. -/
theorem riemannHypothesis_of_weak_realization (H : WeakF1 ℝ) {Γ : WeilTest → H.Cl}
    (realization : ProjectedRealization H.toF1Square Γ) (criterion : WeilCriterion) :
    RiemannHypothesis :=
  riemannHypothesis_of_realization H.toLinear realization criterion

end ArakelovHodge.Weil
