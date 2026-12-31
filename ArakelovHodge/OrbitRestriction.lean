import ArakelovHodge.TranslationPlane

/-!
# N6. Restricting translation graphs to the periodic orbits

For a horizontal fibre with source a, the two graphs of displacement ±x
meet it at a±x. Project the two weighted intersection points to the circle.
The labels keep the lifts distinct even when both endpoints project to a.
-/

open Real MeasureTheory Set
open WeilF1.Geometry.Germ
open WeilF1.Geometry.Germ.Orbit (Divisors Pic Slices)
namespace WeilF1.Geometry.Plane
noncomputable section

abbrev Fibre (p : Nat.Primes) := AddCircle (log (p : ℕ))

def ends (p : Nat.Primes) (a x u v : ℝ) : Divisors p :=
  Finsupp.single ((a + x : ℝ) : Fibre p) u + Finsupp.single ((a - x : ℝ) : Fibre p) v

def restrict (p : Nat.Primes) (a x : ℝ) : Band →ₗ[ℝ] Divisors p where
  toFun F := ends p a x (F.val a (a+x)) (F.val a (a-x))
  map_add' F G := by
    unfold ends
    simp only [Submodule.coe_add, Pi.add_apply, Finsupp.single_add]
    abel
  map_smul' r F := by
    simp only [ends, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply,
      smul_add, Finsupp.smul_single]

theorem restrict_eq (p : Nat.Primes) (a x : ℝ) (F : Band) :
    restrict p a x F = ends p a x (row F x) (row F (-x)) := by
  change ends p a x (F.val a (a+x)) (F.val a (a-x)) = _
  rw [entry, entry, add_sub_cancel_left, show a-x-a = -x by ring]

theorem restrict_lift (p : Nat.Primes) {a b : ℝ} (he : (a : Fibre p) = (b : Fibre p))
    (x : ℝ) (F : Band) : restrict p a x F = restrict p b x F := by
  simp only [restrict_eq, ends, AddCircle.coe_add, AddCircle.coe_sub, he]

theorem degree_restrict (p : Nat.Primes) (a x : ℝ) (F : Band) :
    Germ.Orbit.degree p (restrict p a x F) = row F x + row F (-x) := by
  rw [restrict_eq, ends, map_add, Germ.Orbit.degree_single, Germ.Orbit.degree_single]

def slices (p : Nat.Primes) (a : ℝ) (h : Coeff) : Slices p where
  coeff := h
  cycle n m := restrict p a (ratio n m) (smear h)
  restricts n m hn hm := by
    rw [degree_restrict, row_smear, (chart_order h hn hm).value]
    rfl

/-- The fibre product uses the target as the common coordinate. -/
def compose (F G : Band) : Band := smear (composed F G)

theorem compose_entry (F G : Band) (s u : ℝ) :
    (compose F G).val s u = ∫ t, F.val s t * G.val u t := by
  have he := overlap_eq F G s (u-s)
  rw [overlap, show s+(u-s) = u by ring] at he
  exact he.symm

/-- Compare before taking degree or passing to principal equivalence. -/
theorem restrict_compose (p : Nat.Primes) (a x : ℝ) (F G : Band) :
    restrict p a x (compose F G) =
      ends p a x (overlap F G a x) (overlap F G a (-x)) := by
  rw [restrict_eq, compose, row_smear, overlap_eq, overlap_eq]
  rfl

theorem period_pos (p : Nat.Primes) : 0 < log (p : ℕ) :=
  log_pos (by exact_mod_cast p.prop.one_lt)

def shift (p : Nat.Primes) (j : ℕ) := ((j : ℝ) + 1) * log (p : ℕ)

/-- Exactly the nontrivial positive deck shifts yield a fixed point. -/
theorem return_iff (p : Nat.Primes) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ((a+x : ℝ) : Fibre p) = (a : Fibre p) ↔ ∃ j : ℕ, shift p j = x := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_of_pos_iff (log (p : ℕ)) (period_pos p) hx]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp only [zero_smul] at hn; exact (hx.ne hn).elim
    | succ n => exact ⟨n, by simpa [shift, nsmul_eq_mul] using hn⟩
  · rintro ⟨j, hj⟩
    exact ⟨j+1, by simpa [shift, nsmul_eq_mul] using hj⟩

theorem restrict_return (p : Nat.Primes) (a : ℝ) (j : ℕ) (F : Band) :
    restrict p a (shift p j) F =
      Finsupp.single (a : Fibre p) (row F (shift p j) + row F (-shift p j)) := by
  have hs : (shift p j : Fibre p) = 0 := by
    rw [AddCircle.coe_eq_zero_of_pos_iff (log (p : ℕ)) (period_pos p)
      (show 0 < shift p j by have := period_pos p; unfold shift; positivity)]
    exact ⟨j+1, by simp [shift, nsmul_eq_mul]⟩
  simp only [restrict_eq, ends, AddCircle.coe_add, AddCircle.coe_sub, hs, add_zero,
    sub_zero, Finsupp.single_add]

end
end WeilF1.Geometry.Plane
