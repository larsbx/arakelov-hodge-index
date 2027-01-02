# arakelov-hodge-index

A Mathlib side repository to
[arithmetic-neg2-lattices](https://github.com/larsbx/arithmetic-neg2-lattices). It
contains an Arakelov test instance of that repository's `F1Square ℝ` interface and two
formalisations of proof ladder N3: the conditional Weil-positivity bridge and the
equivalence with the verbatim formal-conjectures criterion. Lean 4.36.0, Mathlib `v4.36.0`,
with no `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Why ℝ, and how it uses the core interface

Arakelov intersection numbers are real numbers: a finite place `p` contributes
`log p`, and the archimedean place contributes Green's-function values.
arithmetic-neg2-lattices defines `F1Square K` over any ordered field `K`, using core
Lean's `grind` classes, which Mathlib provides for `ℝ`. This repository depends on it
and builds `SpecZNeg2.F1Square ℝ` directly, so there is no separate copy of the
interface.

## Contents

| File | Result | Status |
|---|---|---|
| `Arakelov` | `ArakelovData`: fibre `F`, section `O`, vertical components off `O` with a negative definite Gram matrix (**Zariski**), and the Néron–Tate height with **Faltings–Hriljac** `D² = −2ĥ(D)` and **`ĥ ≥ 0`** | Zariski proved per prime in the core repository; Faltings–Hriljac and `ĥ ≥ 0` are **hypotheses** |
| | `gram_surjective`, `exists_correction`: Zariski ⇒ the vertical correction `Φ(D)` exists | proved |
| | `ArakelovData.hodge`: `D ⊥ F, O ⇒ D² ≤ 0`, the arithmetic Hodge index | proved from the three inputs |
| `Core` | `sum_eq_finsetSum`: core's `sum` is Mathlib's `∑` | proved |
| | `toWeak : SpecZNeg2.WeakF1 ℝ`: the data as a core bilinear intersection space with rulings and the weak Hodge index | proved |
| | `toF1Square : SpecZNeg2.F1Square ℝ`: rulings `F` and `O − (O²/2)F`; it is `toWeak.toF1Square`, so numerical independence and the strict Hodge index come from the core's `WeakF1.radical` | proved |
| | `toLinear`: the core `F1Square.Linear` structure | proved |
| | `kernel_negSemiDef`, `weil_bound`: the core Frobenius-kernel theorem and Weil bound on any Arakelov surface | proved from the core theorems |
| `Instances` | `projLine c`: `ℙ¹_ℤ`, for every value `c` of `O²` | **unconditional** |
| | `blowup p hp c`: `ℙ¹_ℤ` blown up at a point of the fibre over `p` that is not on `O`, so the exceptional curve has `C₁² = −log p` | **unconditional** |
| | `projLine_F1Square`, `blowup_F1Square`, `blowup_kernel_negSemiDef` | **unconditional** |
| `WeilCriterion` | `WeilTest`, `W`, `WeilCriterion` | test domain, explicit-formula functional and classical input |
| `Weil` | `ProjectedRealization`, `finite_positivity`, `functional_positivity`, `riemannHypothesis_of_weak_realization` | kernel and functional positivity from realization, with the classical criterion required for the RH implication |
| `WeilEquivalence` | `weilArchimedean`, `weilNonArchimedean`, `IsTestFunction`, `WeilCriterion`: copied verbatim from formal-conjectures (`RiemannHypothesisEquivalents`); `WeilCriterion` is a `Prop` | definitions; the criterion is **only a hypothesis** |
| | `testSpace` (`T`), `K`, `B f g = K(f ⋆ ǧ)`; `B_add`, `B_smul`, `B_symm`: `B` is bilinear and symmetric on `T` | proved (Archimedean integrability, finite prime sums) |
| | `Realization`: a linear `F1Square ℝ` with `Γ_g ⊥ F₁, F₂` and `Γ_f · Γ_g = K(f ⋆ ǧ)` | definition |
| | **(a)** `Realization.le_zero`: `Realization → ∀ g ∈ T, K(g ⋆ ǧ) ≤ 0`, from one class | proved |
| | **(b)** `realization_of`: the converse, through `weilSpace : WeakF1 ℝ` on `T × ℝ²` | proved |
| | **(c)** `realization_iff_RH`: `WeilCriterion → (Realization ↔ RiemannHypothesis)` | proved; criterion a hypothesis |
| `WeilProved` | `weilCriterion : WeilCriterion`: Weil's criterion **proved**, by `FleetWeilCriterion.weil_positivity_criterion` from `WeilProof/` | proved (ported proof, standard axioms) |
| | `realization_iff_riemannHypothesis : Realization ↔ RiemannHypothesis` | proved, **no hypothesis** |
| `WeilProof/` | 67 modules: the proof of Weil's criterion from QuantQJ/palomar-weil-criterion (Apache-2.0), ported to Lean 4.36.0 with two Mathlib lemma renames (`WeilProof/PORTING.md`) | third-party proof, built and audited here |

## Scope

- The instances have genus 0, so the Faltings–Hriljac input is vacuous.
- For genus ≥ 1, an instance would need a formal proof that particular Néron–Tate
  heights are positive. Mathlib has no height theory for this, so those inputs stay
  hypotheses of `ArakelovData`.
- An Arakelov surface `X → Spec ℤ` has one fibration, not two. Here the second
  "ruling" is built from the section `O`. This makes the instance a test of the
  interface's *axioms*, not a model of `Spec ℤ ×_{𝔽₁} Spec ℤ`.

## Obligations here

This repository carries the Mathlib obligations on the
[proof ladder](https://github.com/larsbx/arithmetic-neg2-lattices/blob/main/docs/proof-ladder.md):

- ~~**N1** Re-pin `SpecZNeg2` to core `main`~~ done at `9384ec0`, which includes
  `Realize`, `Countermodel` and `kernel_realizable`.
- ~~**N2** Make `toF1Square` an instance of the core weak-Hodge constructor~~ done in core `705d563`.
  Here `toF1Square = toWeak.toF1Square`.
- **N3** The conditional bridge uses Mathlib’s `RiemannHypothesis`. See the
  [Weil criterion and its hypotheses](docs/weil-criterion.md).
  `WeilEquivalence` gives the equivalence form: with formal-conjectures'
  `weil_positivity_criterion` statement, word for word, as the hypothesis,
  `realization_iff_RH : WeilCriterion → (Realization ↔ RiemannHypothesis)`. Direction (a)
  needs only one class; the analytic work is in (b), the bilinearity and symmetry of
  `K(f ⋆ ǧ)`. Neither file constructs the classes geometrically (N6) or proves the
  criterion (N4) or RH.
- ~~**N4** Formalise Weil's criterion~~ done for `WeilEquivalence`: `WeilF1.weilCriterion` is proved
  by the ported palomar proof, so `realization_iff_riemannHypothesis` holds with no hypothesis.
  The criterion of `ArakelovHodge.Weil` (#7) is a different statement, over complex test
  functions, and is **not** discharged here.
- **N5** Faltings–Hriljac and `ĥ ≥ 0` stay hypotheses until Mathlib has Néron–Tate
  heights (tracking only).
- **N6** [Geometric reduction and diagonal obstruction](docs/n6.md).
  `Geometry.concentration` is proved unconditionally. Under the stated surface and
  intersection assumptions, `Geometry.no_finite_diagonal` excludes a single class
  representing regularized diagonal evaluation on all tests.
  [The cutoff limit](ArakelovHodge/Diagonal.lean) recovers the mixed kernel on
  coefficients. [Translated probes](ArakelovHodge/ReturnTests.lean) detect each
  extra value or first derivative weight at the identity and oriented prime powers.
  [The tangential germ calculation](docs/n6-germ.md) proves descent on local
  equations and on labelled orbit divisors modulo principal changes. The
  finite normalization requires additional data. For the [log plane](docs/n6-plane.md),
  `Plane.surface_witness` constructs the surface, graph classes, descent and
  mixed intersections. `Plane.index_iff` isolates the remaining weak Hodge
  inequality. [Ruling sections](docs/n6-sections.md) have a global restriction
  bound and satisfy the full numerical estimates on short strips and suitable
  neighbourhoods of arbitrary finite sets. On every bounded strip,
  [the moment reduction](docs/n6-moments.md) proves the mixed bound on a
  finite-codimensional subspace. [Strip certificates](docs/n6-certificates.md)
  give an explicit cutoff for every width and prove strict positivity of
  every reduced matrix for widths through $1/64$. The [inverse-Gram bound and first-return benchmark](docs/n6-aec.md)
  give quantitative lower bounds and compare residual witnesses across $\log 2$.
  The [first-return comparison](docs/n6-full-response.md) proves nonnegativity
  for every band supported on a translated strip of width at most $7/10$.
  [The four controls](ArakelovHodge/N6Signs.lean) impose no moment conditions.
  See the [AEC milestones](docs/n6.md#aec-research-roadmap). The general signs and
  identification with arithmetic-site cycles are open.
  [The support filtration](ArakelovHodge/WeilLocal.lean) gives
  `RiemannHypothesis ↔ ∀ a, RealizationOn (suppSpace a)`. For `2a < log 2` no prime
  enters, and the realization on `suppSpace a` is equivalent to the archimedean
  inequality `ArchPositivity a`, which is stated, not proved. See the [N4 verification](docs/n4-acceptance.md).

## Build / test

```
lake exe cache get   # Mathlib build cache
lake build
./test/run.sh        # axiom audit, no-sorry check, mutants must be rejected
```
