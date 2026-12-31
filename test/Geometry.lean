import ArakelovHodge.WeilGeometry

open WeilF1 WeilF1.Geometry SpecZNeg2

variable {S : Surface} (G : Graphs S) (A : S.Sections) (I : Intersections G)

include G A I in

-- The exact existential statement, with each input checked separately.
example : Realization := by
  fail_if_success exact realization G A
  fail_if_success exact realization G I
  exact realization G A I

include I in
example (f g : T) : S.pair (G.cls f) (G.cls g) = B f g := by
  fail_if_success exact kernel G I g f
  fail_if_success have bad : S.pair (G.cls f) (G.cls g) = -B f g := kernel G I f g
  exact kernel G I f g

-- A null test cannot be declared independent by fiat.
include I in
example : ¬ A.weak.NumIndep (G.cls ∘ (fun _ : Fin 1 => (0 : T))) := by
  rw [independent_iff G A I]
  intro h
  have contra := h (fun _ => 1) ⟨0, one_ne_zero⟩
  simp [Q, SpecZNeg2.sum, B_zero] at contra

-- The unweighted transpose already fails on a constant log-coordinate probe.
example : adj (fun _ => 1) 1 ≠ (1 : ℝ) := by
  simp [adj]
