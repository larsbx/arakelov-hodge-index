import ArakelovHodge.FirstReturnProjection
import ArakelovHodge.FirstReturnDefect

open Set MeasureTheory Matrix
namespace WeilF1.LogarithmicMoments
noncomputable section
open FirstReturnArithmetic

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
