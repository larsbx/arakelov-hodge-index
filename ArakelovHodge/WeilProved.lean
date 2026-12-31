import ArakelovHodge.WeilEquivalence
import FleetWeilRH

/-!
# Weil's criterion, discharged (proof ladder N4)

`WeilF1.WeilCriterion` is formal-conjectures' `weil_positivity_criterion` statement, word for
word. `FleetWeilCriterion.weil_positivity_criterion` proves the same statement. It comes from
QuantQJ/palomar-weil-criterion, ported to Lean 4.36.0 in `WeilProof/` (see
`WeilProof/PORTING.md`). With it, the realization of N3 is **equivalent** to RH, with no
hypothesis left.

**Not claimed.** This does not construct the classes `Γ_g` (ladder N6), and does not prove RH.
-/

namespace WeilF1

/-- **Weil's positivity criterion**, proved. -/
theorem weilCriterion : WeilCriterion := FleetWeilCriterion.weil_positivity_criterion

/-- **Realization ⇔ RH**, unconditionally. -/
theorem realization_iff_riemannHypothesis : Realization ↔ RiemannHypothesis :=
  realization_iff_RH weilCriterion

end WeilF1
