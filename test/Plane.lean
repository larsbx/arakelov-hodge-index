import ArakelovHodge.TranslationComparison
import ArakelovHodge.ReturnTests

open Real MeasureTheory
open WeilF1 WeilF1.Geometry WeilF1.Geometry.Plane

-- No hypotheses about classes, an index theorem, or a sign.
example : ∃ S : Surface, ∃ G : Graphs S, Descends G ∧ Intersections G := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact ⟨surface, graphs extension p 0, descent extension p 0, intersections extension p 0⟩

-- Moving either fundamental domain does not change the answer at any radius.
example (a b c d t : ℝ) (F G : Band) : truncate a b t F G = truncate c d t F G := by
  rw [truncate_eq, truncate_eq]

-- A change of extension, prime and fibre cannot change a tested intersection.
example (E E' : Extension) (p q : Nat.Primes) (a b : ℝ) (f g : T) :
    surface.pair ((graphs E p a).cls f) ((graphs E p a).cls g) =
      surface.pair ((graphs E' q b).cls f) ((graphs E' q b).cls g) := by
  rw [comparison, comparison]

-- Check the actual restriction classes under independent principal moves.
open WeilF1.Geometry.Germ.Orbit in
example (E : Extension) (p : Nat.Primes) (a : ℝ) (h : Coeff) (L : ℕ → ℕ → Loop p) :
    (pullback p a (coeffClass (graphs E p a) h)).classes = ((slices p a h).move L).classes := by
  rw [restriction_map, Slices.move_classes]

-- Half a period is not a return.
example (p : Nat.Primes) (a : ℝ) :
    ((a + log (p : ℕ) / 2 : ℝ) : Fibre p) ≠ (a : Fibre p) := by
  have hp := period_pos p
  rw [Ne, return_iff p a (half_pos hp)]
  rintro ⟨j, hj⟩
  unfold shift at hj
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hp.le]

-- The positive and negative lifts can have different weights even
-- though their endpoints coincide on the quotient.
example (p : Nat.Primes) (a b : ℝ) (j : ℕ) :
    ∃ F G : Band, 0 < sheetMass p a b (shift p j) F G ∧
      sheetMass p a b (-shift p j) F G = 0 := by
  let x := shift p j
  have hp := period_pos p
  have hx : 0 < x := by unfold x shift; positivity
  obtain ⟨f, g, h, hv⟩ := localized x (x / 2) (by positivity)
  have hn := hv (-x) (by rw [abs_of_neg (by linarith : -x - x < 0)]; linarith)
  refine ⟨smear (tested f), smear (tested g), ?_⟩
  rw [sheetMass_eq, sheetMass_eq]
  change 0 < log (p : ℕ) * (composed (smear (tested f)) (smear (tested g))).val x ∧
    log (p : ℕ) * (composed (smear (tested f)) (smear (tested g))).val (-x) = 0
  rw [composed_tested]
  exact ⟨mul_pos hp h, mul_eq_zero_of_right _ hn⟩
