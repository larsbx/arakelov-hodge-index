import ArakelovHodge.ResidualBounds

/-!
# A certificate in the coordinates of a finite family of lifts

The family may be redundant. Its moments must span. Only the individual
columns require analytic error estimates.
-/

open Matrix MeasureTheory Polynomial Set
namespace WeilF1.Geometry.Plane
noncomputable section

variable {n : ℕ}

def combination (L : Fin n → Band) (x : Fin n → ℝ) := ∑ i, x i • L i

private theorem swap_J (F G : Band) : interaction F G = interaction G F := by
  unfold interaction
  rw [intersection_symm F G]
  ring

private theorem expand_J (L : Fin n → Band) (x : Fin n → ℝ) (F : Band) :
    interaction (combination L x) F = ∑ i, x i * interaction (L i) F := by
  let f : Band →ₗ[ℝ] ℝ :=
    { toFun := fun G => interaction G F
      map_add' := fun G H => interaction_add G H F
      map_smul' := fun r G => interaction_smul r G F }
  change f (∑ i, x i • L i) = ∑ i, x i * f (L i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul f (x i) (L i)

def liftMatrix (L : Fin n → Band) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => interaction (L i) (L j)

private theorem lift_value (L : Fin n → Band) (x : Fin n → ℝ) :
    x ⬝ᵥ (liftMatrix L *ᵥ x) = defect (combination L x) := by
  have hd (F : Band) : defect F = interaction F F := by unfold defect interaction; ring
  rw [hd, expand_J]
  apply Finset.sum_congr rfl
  intro i _
  rw [swap_J (L i), expand_J]
  congr 1
  change (∑ j, interaction (L i) (L j) * x j) = _
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_comm _ _).trans (congrArg (x j * ·) (swap_J (L i) (L j)))

/-- A scalar reserve for the Euclidean norm in the chosen coordinates. -/
def reserveCost (b : ℝ) (ε : Fin n → ℝ) := ∑ i, b * (ε i)^2

def adjusted (b : ℝ) (L : Fin n → Band) (ε : Fin n → ℝ) :=
  liftMatrix L - diagonal (fun _ => reserveCost b ε)

namespace Cut
variable {b : ℝ} (c : Cut b) (a : ℝ)

theorem certify_columns (L : Fin n → Band) (hl : ∀ i, L i ∈ strip a b)
    (cover : ∀ y : Fin c.size → ℝ, ∃ x, momentsMap c.size (combination L x) = y)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (rep : ∀ i, ∀ K ∈ high a b c.size, interaction K (L i) = ∫ t, row K t * g i t)
    (p : Fin n → ℝ[X]) (hp : ∀ i, (p i).natDegree < c.size)
    (ε : Fin n → ℝ) (he : ∀ i, ∀ t ∈ Icc a (a+b), |g i t - (p i).eval t| ≤ ε i)
    {m : ℕ} {A E : GramBox.Mat n} {B : Matrix (Fin m) (Fin n) ℚ} {d : Fin n → ℚ}
    (hc : GramBox.check A E B d = true)
    (box : GramBox.Encloses A E (adjusted b L ε)) : (c.matrix a).PosSemidef := by
  have hs : (liftMatrix L).IsSymm := Matrix.IsSymm.ext fun i j => swap_J (L j) (L i)
  have hps := GramBox.sound hc (Matrix.isHermitian_iff_isSymm.mpr
    (hs.sub (diagonal_transpose (fun _ => reserveCost b ε)))) box
  rw [matrix, matrix_iff]
  intro y
  obtain ⟨x, hx⟩ := cover y.val
  let F : ↥(strip a b) := ⟨combination L x,
    (strip a b).sum_mem fun i _ => (strip a b).smul_mem _ (hl i)⟩
  have hf : (c.read a).rangeRestrict F = y := Subtype.ext hx
  let r := (∑ i, x i ^ 2) * reserveCost b ε
  have hr : 0 ≤ r := by
    have hb := c.pos
    unfold r reserveCost
    positivity
  have hm : 0 ≤ defect F.val - r := by
    have h := hps.dotProduct_mulVec_nonneg x
    rw [star_trivial, sub_mulVec, dotProduct_sub, lift_value] at h
    have hd : x ⬝ᵥ (diagonal (fun _ => reserveCost b ε) *ᵥ x) = r := by
      unfold dotProduct r
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mulVec_diagonal]
      ring
    rwa [hd] at h
  rw [← hf]
  apply hm.trans
  apply (c.residual_iff a F hr).mpr
  intro K hk
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    c.mixed_uniform a (L i) (g i) (hg i) (rep i) (p i) (hp i) (he i) hk
  rw [← Finset.mul_sum] at hsum
  change interaction K (combination L x) ^ 2 ≤ _
  rw [swap_J, expand_J]
  simp_rw [fun i => swap_J (L i) K]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ x (fun i => interaction K (L i))).trans
  have ht := hsum.trans (mul_le_mul_of_nonneg_right (c.kernel_gap a hk)
    (show 0 ≤ reserveCost b ε by have hb := c.pos; unfold reserveCost; positivity))
  unfold r
  rw [mul_left_comm (defect K)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Cut
end
end WeilF1.Geometry.Plane
