import ArakelovHodge.FirstReturnExactEven
import ArakelovHodge.FirstReturnExactOdd
import ArakelovHodge.FirstReturnCells
import ArakelovHodge.FirstReturnProjection
import ArakelovHodge.FirstReturnDefect

open Set MeasureTheory Matrix
namespace WeilF1.LogarithmicMoments
noncomputable section
open FirstReturnArithmetic

/-- A single adjusted entry, before integration. -/
def density (p q r : Modes → ℝ → ℝ) (i j : Modes) (t : ℝ) :=
  p i t * q j t - 10 * (r i t * r j t)

/-- Cell coefficients and an exact arithmetic equality, with no real
matrix enclosure premise. The two jumps may have either endpoint value. -/
def CellWitness (f : ℝ → ℝ) (v : ℚ) : Prop :=
  ∃ l m r : List ℚ,
    (∀ t ∈ Ioo 0 (7/1000), f t = centred l (coord t)) ∧
    (∀ t ∈ Ioo (7/1000) (693/1000), f t = centred m (coord t)) ∧
    (∀ t ∈ Ioo (693/1000) width, f t = centred r (coord t)) ∧
    cellsQ l m r = v

theorem identify_block {n : ℕ} {p q r : Modes → ℝ → ℝ}
    (hpq : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width))
    (hrr : ∀ i j, IntegrableOn (fun t => r i t * r j t) (Icc 0 width))
    (ι : Fin n → Modes) (B : GramBox.Mat n)
    (hw : ∀ i j, CellWitness (density p q r (ι i) (ι j)) (B i j)) :
    (adjusted p q r).submatrix ι ι = Matrix.of fun i j => (B i j : ℝ) := by
  ext i j
  obtain ⟨a,b,c,hl,hm,hr,hv⟩ := hw i j
  have hi : IntegrableOn (density p q r (ι i) (ι j)) (Icc 0 width) :=
    (hpq _ _).sub ((hrr _ _).const_mul 10)
  have h := cells_integral hi a b c hl hm hr
  unfold density at h
  rw [integral_sub (hpq (ι i) (ι j)) ((hrr (ι i) (ι j)).const_mul 10),
    integral_const_mul, hv] at h
  exact h

theorem exact_enclosures {p q r : Modes → ℝ → ℝ}
    (hpq : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width))
    (hrr : ∀ i j, IntegrableOn (fun t => r i t * r j t) (Icc 0 width))
    (he : ∀ i j, CellWitness (density p q r (.inl i) (.inl j)) (Even.exactQ i j))
    (ho : ∀ i j, CellWitness (density p q r (.inr i) (.inr j)) (Odd.exactQ i j)) :
    GramBox.Encloses Even.center Even.radii
      ((adjusted p q r).submatrix (Sum.inl : Fin 17 → Modes) Sum.inl) ∧
    GramBox.Encloses Odd.center Odd.radii
      ((adjusted p q r).submatrix (Sum.inr : Fin 16 → Modes) Sum.inr) := by
  rw [identify_block hpq hrr Sum.inl Even.exactQ he,
    identify_block hpq hrr Sum.inr Odd.exactQ ho]
  exact ⟨Even.exact_enclosed, Odd.exact_enclosed⟩

/-- A sufficient test for the actual defect on a given strip row. -/
theorem projected_defect {F : Geometry.Plane.Band} (hf : F ∈ Geometry.Plane.strip 0 width)
    {p q r : Modes → ℝ → ℝ}
    (hp : Parity p) (hq : Parity q) (hr : Parity r)
    (hs : (entries p q).IsSymm)
    (hpq : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width))
    (hrr : ∀ i j, IntegrableOn (fun t => r i t * r j t) (Icc 0 width))
    (he : GramBox.Encloses Even.center Even.radii
      ((adjusted p q r).submatrix (Sum.inl : Fin 17 → Modes) Sum.inl))
    (ho : GramBox.Encloses Odd.center Odd.radii
      ((adjusted p q r).submatrix (Sum.inr : Fin 16 → Modes) Sum.inr))
    (x : Modes → ℝ) {u : ℝ → ℝ} {L : ℝ}
    (hu : Continuous u)
    (hL : ∀ t ∈ Icc 0 width, ∀ s ∈ Icc 0 width, |u t-u s| ≤ L*|t-s|)
    (hm : ∀ k < 33, (∫ t in Icc 0 width, u t * t ^ k) = 0)
    (hi : IntegrableOn (fun t => mix x r t ^ 2) (Icc 0 width))
    (hur : IntegrableOn (fun t => u t * mix x r t) (Icc 0 width))
    (hexpand : comparison (Geometry.Plane.row F) =
      pairing (mix x p) (mix x q) + 2 * pairing u (mix x r) + comparison u) :
    0 ≤ Geometry.Plane.defect F := by
  have hsym : (entries r r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [entries, Matrix.of_apply, pairing, mul_comm]
  have ht : (adjusted p q r).IsSymm := hs.sub (hsym.smul (10:ℝ))
  exact (schur_transfer hu hL hm hi hur hexpand (ht.submatrix _) (ht.submatrix _)
    he ho _ _ (projected_form hp hq hr hs hpq hrr x)).trans
      (Geometry.Plane.comparison_le_defect hf)

end
end WeilF1.LogarithmicMoments
