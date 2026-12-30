# WeilProof: Weil's criterion, ported to Lean 4.36.0

These 67 modules are the proof of Weil's positivity criterion from
[QuantQJ/palomar-weil-criterion](https://github.com/QuantQJ/palomar-weil-criterion) at commit
`1c9ff2d2b3bcb92d3faad1e36e33460b19a24930` (Lean and Mathlib `v4.35.0`, Apache-2.0; see `LICENSE`
and `NOTICE`). They are the import closure of `FleetWeilRH`, which proves
`FleetWeilCriterion.weil_positivity_criterion`. The palomar files `Challenge`, `Solution`,
`Statements` and `Verify` are not copied.

## Changes for Lean and Mathlib `v4.36.0`

Only two lemma renames in Mathlib, in `Residue`, `ExpSumLowerBound` and `Jensen`:

| `v4.35.0` | `v4.36.0` |
|---|---|
| `integral_finset_sum`, `intervalIntegral.integral_finset_sum` | `integral_finsetSum`, `intervalIntegral.integral_finsetSum` |
| `continuous_finset_sum` | `continuous_finsetSum` |

No statement, definition or proof step was otherwise changed. Module names are unchanged.

## Use here

`ArakelovHodge/WeilProved.lean` discharges `WeilF1.WeilCriterion` with
`FleetWeilCriterion.weil_positivity_criterion`. The two statements are the same
formal-conjectures text in different namespaces, so the proof is the theorem itself.
`test/Axioms.lean` prints its axioms.
