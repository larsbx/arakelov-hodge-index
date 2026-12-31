import ArakelovHodge.Concentration

open WeilF1 WeilF1.Geometry
open scoped CompactlySupported Convolution

-- Check the strict inequality even for the endpoint C = 0.
example : ∃ f : T, B f f ≠ 0 := by
  obtain ⟨f, h, _, bad⟩ := concentration 0 le_rfl
  refine ⟨f, ?_⟩
  intro e
  simp [e] at bad

-- Pin the original predicate, including the exact correlation, on all scales.
example (C : ℝ) (hC : 0 ≤ C) : ∃ f h : T,
    ⇑(h : C_c(ℝ, ℝ)) =
      (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (f : C_c(ℝ, ℝ)) (-x)) ∧
    C * (-B h h) < B f f ^ 2 :=
  concentration C hC

-- A theorem still awaiting the analytic input cannot pass this control.
example {S : Surface} (G : Graphs S) (A : S.Sections) (I : Intersections G) :
    ¬ ∃ Δ, ∀ f, G.diagonal (G.cls f) = S.pair (G.cls f) Δ := by
  fail_if_success exact no_diagonal G A I
  exact no_finite_diagonal G A I
