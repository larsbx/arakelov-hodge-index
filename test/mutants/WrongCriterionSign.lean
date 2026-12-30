import ArakelovHodge
open Real
open scoped CompactlySupported Convolution ContDiff
-- Weil's criterion with the inequality reversed. The ported proof proves the `≤ 0` form
-- (`WeilF1.weilCriterion`); the same term against `0 ≤` must fail.
example : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → WeilF1.IsTestFunction g →
    0 ≤ WeilF1.weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, WeilF1.weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) :=
  FleetWeilCriterion.weil_positivity_criterion
