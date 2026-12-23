# arakelov-hodge-index

A Mathlib side repository to
[arithmetic-neg2-lattices](https://github.com/larsbx/arithmetic-neg2-lattices). It
contains an Arakelov test instance of that repository's `F1Square` interface, item 3 of
its open list. Lean 4.36.0, Mathlib `v4.36.0`, with no `sorry` and only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Why ℝ

`F1Square.pair` takes values in `Rat`. Arakelov intersection numbers are real numbers:
a finite place `p` contributes `log p`, and the archimedean place contributes
Green's-function values. So an Arakelov surface can't be an instance of the core
interface as it stands. This repository restates the interface over `ℝ`, as a
symmetric bilinear form on a real vector space.

## Contents

| File | Result | Status |
|---|---|---|
| `F1SquareR` | `F1SquareR`: rulings `F₁, F₂` (`F₁² = F₂² = 0`, `F₁·F₂ = 1`) and the Hodge index on their complement | interface |
| | `F1SquareR.kernel_nonpos`: for any classes, the projected kernel `Cᵢ·Cⱼ − (Cᵢ·F₁)(Cⱼ·F₂) − (Cᵢ·F₂)(Cⱼ·F₁)` is negative semidefinite | proved |
| `Arakelov` | `ArakelovData`: fibre `F`, section `O`, vertical components off `O` with a negative definite Gram matrix (**Zariski**), and the Néron–Tate height with **Faltings–Hriljac** `D² = −2ĥ(D)` and **`ĥ ≥ 0`** | Zariski proved per prime in the core repository; Faltings–Hriljac and `ĥ ≥ 0` are **hypotheses** |
| | `gram_surjective`, `exists_correction`: Zariski ⇒ the vertical correction `Φ(D)` exists | proved |
| | `ArakelovData.hodge`: `D ⊥ F, O ⇒ D² ≤ 0`, the arithmetic Hodge index | proved from the three inputs |
| | `toF1SquareR`: rulings `F` and `O − (O²/2)F` | proved |
| `Instances` | `projLine c`: `ℙ¹_ℤ`, for every value `c` of `O²` | **unconditional** |
| | `blowup p hp c`: `ℙ¹_ℤ` blown up at a point of the fibre over `p` that is not on `O`, so the exceptional curve has `C₁² = −log p` | **unconditional** |
| | `blowup_kernel_nonpos`: the Frobenius-kernel theorem on the blow-up | **unconditional** |

## Scope

- The instances have genus 0, so the Faltings–Hriljac input is vacuous.
- For genus ≥ 1, an instance would need a formal proof that particular Néron–Tate
  heights are positive. Mathlib has no height theory for this, so those inputs stay
  hypotheses of `ArakelovData`.
- An Arakelov surface `X → Spec ℤ` has one fibration, not two. Here the second
  "ruling" is built from the section `O`. This makes the instance a test of the
  interface's *axioms*, not a model of `Spec ℤ ×_{𝔽₁} Spec ℤ`.

## Build / test

```
lake exe cache get   # Mathlib build cache
lake build
./test/run.sh        # axiom audit, no-sorry check, mutants must be rejected
```
