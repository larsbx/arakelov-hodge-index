# N4 acceptance at the pinned revision

At [#8, head 2ab8a335](https://github.com/larsbx/arakelov-hodge-index/tree/2ab8a3352813d33be2ff5879787d21b564833e9b),
[WeilProved.lean](https://github.com/larsbx/arakelov-hodge-index/blob/2ab8a3352813d33be2ff5879787d21b564833e9b/ArakelovHodge/WeilProved.lean)
applies `FleetWeilCriterion.weil_positivity_criterion` directly as
`WeilF1.WeilCriterion`. This direct type check matters because the two copies
of the definitions live in different namespaces. Applying
`realization_iff_RH` then gives `Realization ↔ RiemannHypothesis` with no
remaining parameter. Neither side of that equivalence is supplied.

## Evidence for N4 alone

* The [push job](https://github.com/larsbx/arakelov-hodge-index/actions/runs/52852055136/job/163611895267)
  and [PR job](https://github.com/larsbx/arakelov-hodge-index/actions/runs/52852079787/job/163611978820)
  both built `ArakelovHodge.WeilProved` and completed 18,453 jobs with Lean
  4.36.0. The PR checkout was the test merge `bd81df8` onto `8ba8fe9`.
  Both logs report the standard-axiom check, source check and rejection of six
  mutants including `WrongCriterionSign`. The script prints an aggregate
  result. Its source grep covers the first-party library. The axiom audit
  also checks the imported theorem and both wrappers transitively.
* A byte comparison against
  [palomar at 1c9ff2d2](https://github.com/QuantQJ/palomar-weil-criterion/tree/1c9ff2d2b3bcb92d3faad1e36e33460b19a24930)
  matched all 67 copied Lean files after replacing `integral_finset_sum` by
  `integral_finsetSum` and `continuous_finset_sum` by `continuous_finsetSum`.
  Only `Residue`, `ExpSumLowerBound` and `Jensen` needed those substitutions.
  This checks port provenance. It is not a hand review of the analytic proof.
* [WeilEquivalence.lean](https://github.com/larsbx/arakelov-hodge-index/blob/2ab8a3352813d33be2ff5879787d21b564833e9b/ArakelovHodge/WeilEquivalence.lean)
  has Git blob `2d96e3b16f132b75cc685977383924b89a7838b3` on both the base
  and pinned head. The geometric reduction uses that exact
  interface. The later concentration proof imports `FleetWeilRH` for the
  shrinking probes and their transform identities. The complex-test criterion of #7 stays separate.

To replay N4, use a clean checkout of the full head above and run
`lake exe cache get`, `lake build`, `lake env lean test/Axioms.lean` and
`./test/run.sh`. [#8](https://github.com/larsbx/arakelov-hodge-index/pull/8)
merged at [a58252a](https://github.com/larsbx/arakelov-hodge-index/commit/a58252ae2a308ba1d0e5115dd1349642bd05f129).
The [post-merge job](https://github.com/larsbx/arakelov-hodge-index/actions/runs/52979168519/job/164033802544)
passed 18,457 build jobs, the standard-axiom check, the N6 geometric controls
and all six negative tests.
