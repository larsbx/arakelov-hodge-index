import ArakelovHodge
open WeilF1
open scoped CompactlySupported Convolution
-- Realization with the wrong sign: the Hodge index forces `K(g ⋆ ǧ) ≤ 0`, not `≥ 0`.
-- The same proof with `≤ 0` is accepted (`Realization.le_zero`); this must fail.
example (hR : Realization) (g : T) :
    0 ≤ K (⇑(g : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) := by
  obtain ⟨S, L, Γ, horth, hΓ⟩ := hR
  rw [← hΓ g g]; exact L.sq_nonpos (horth g).1 (horth g).2
