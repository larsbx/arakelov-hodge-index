import ArakelovHodge.GermObstructions
import ArakelovHodge.OrbitDescent

open WeilF1 WeilF1.Geometry WeilF1.Geometry.Germ Real Filter Topology

-- Both binomials agree at t = 0. Their orders distinguish contact from a miss.
example : fan 0 1 1 0 = fan 0 1 2 0 ∧ contact 0 1 1 = 1 ∧ contact 0 1 2 = 0 := by
  rw [contact_eq (by decide : 0 < (1 : ℕ)), contact_eq (by decide : 0 < (2 : ℕ))]
  norm_num [fan, corner]

-- A common monomial factor shifts the exponent by an affine germ.
example (h : Coeff) (a b : ℝ) :
    order (fun t => chart h 1 1 t + (a + b*t)) = folded h 0 := by
  have he : ModAffine (fun t => chart h 1 1 t + (a + b*t)) (chart h 1 1) :=
    ⟨a, b, Eventually.of_forall fun _ => rfl⟩
  simpa [ratio] using (he.symm.transport (chart_order h one_pos one_pos)).value

-- The same multiplicity is seen at (2, 6) as at (1, 3).
example : contact (log 3) 2 6 = contact (log 3) 1 3 := by
  rw [contact_eq (by decide : 0 < (6 : ℕ)), contact_eq (by decide : 0 < (3 : ℕ))]
  norm_num [exp_log (by norm_num : (0 : ℝ) < 3)]

-- Shifting the finite constant gives another convergent quotient trace,
-- and some mixed pair observes the change.
example : ∃ f g, WeilF1.Geometry.Germ.trace (calibration + 1) (classOf (mixed f g)) ≠ B f g := by
  by_contra! h
  have he := (calibration_iff _).mp h
  linarith

example (h k : Coeff) (he : Equivalent h k) (κ : ℝ) :
    traceAt κ (classOf h) = traceAt κ (classOf k) :=
  congrArg (traceAt κ) (show classOf h = classOf k from Quotient.sound he)

example {S : Surface} (G : Graphs S) (hr : RespectsLocal G)
    (hp : ∀ f g, S.pair (G.cls f) (G.cls g) =
      WeilF1.Geometry.Germ.trace calibration (classOf (mixed f g))) :
    Intersections (regularize G) :=
  WeilF1.Geometry.Germ.intersections G hr hp

-- Moving all representatives by periodic principal divisors is invisible.
open WeilF1.Geometry.Germ.Orbit in
example {p : Nat.Primes} (d : Slices p) (L : ℕ → ℕ → Loop p) :
    Quotient.mk (orbitSetoid p) (d.move L) = Quotient.mk (orbitSetoid p) d :=
  Quotient.sound (d.move_classes L)
