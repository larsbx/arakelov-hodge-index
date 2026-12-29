import ArakelovHodge.Weil

open ArakelovHodge.Weil SpecZNeg2

-- The geometric premise alone leaves an explicit analytic argument to supply.
example (H : WeakF1 ℝ) (Γ : WeilTest → H.Cl)
    (realization : ProjectedRealization H.toF1Square Γ) : RiemannHypothesis :=
  riemannHypothesis_of_weak_realization H realization
