import ArakelovHodge.Weil

open ArakelovHodge.Weil SpecZNeg2

-- The kernel with a positive Weil sign does not supply the realization premise.
example (H : WeakF1 ℝ) (Γ : WeilTest → H.Cl) (criterion : WeilCriterion)
    (wrongSign : ∀ (n : ℕ) (f : Fin n → WeilTest) (i j : Fin n),
      proj (SpecZNeg2.gram H.toF1Square.pair
        (F1Square.Linear.fam (S := H.toF1Square) (Γ ∘ f))) i j =
          W (correlation (f i) (f j))) : RiemannHypothesis :=
  riemannHypothesis_of_weak_realization H (Γ := Γ) wrongSign criterion
