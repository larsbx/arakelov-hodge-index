import ArakelovHodge.Incidence

/-!
# N6. Compact transverse kernels with two boundary rulings

Coordinates consist of a translation band and the two total ruling degrees.
Subtract the band's own degree pairing before inserting the total degrees.
Thus two pure bands intersect by the fundamental-domain construction, even
if neither degree vanishes. No index or section condition enters.
-/

open Real MeasureTheory
open scoped Convolution
namespace WeilF1.Geometry.Plane
noncomputable section

theorem intersection_symm (F G : Band) : intersection F G = intersection G F := by
  rw [intersection_eq, intersection_eq, convolution, convolution,
    convolution_reflect (row F) (row G), K_neg]

theorem intersection_add (F G H : Band) :
    intersection (F+G) H = intersection F H + intersection G H := by
  rw [intersection_eq, intersection_eq, intersection_eq, convolution, map_add,
    (convolution_exists F H).add_distrib (convolution_exists G H)]
  exact K_add (composed F H).property.1 (composed F H).property.2
    (composed G H).property.1 (composed G H).property.2

theorem intersection_smul (r : ℝ) (F G : Band) :
    intersection (r • F) G = r * intersection F G := by
  rw [intersection_eq, intersection_eq, convolution, map_smul, smul_convolution, K_smul]
  rfl

theorem intersection_zero (G : Band) : intersection 0 G = 0 := by
  simpa using (intersection_smul 0 0 G)

def moment (w : ℝ → ℝ) (hw : Continuous w) : Band →ₗ[ℝ] ℝ where
  toFun F := ∫ x, row F x * w x
  map_add' F G := by
    have hi (H : Band) : Integrable (fun x => row H x * w x) :=
      ((smooth H).continuous.mul hw).integrable_of_hasCompactSupport (compact H).mul_right
    simp only [map_add, Pi.add_apply, add_mul]
    exact integral_add (hi F) (hi G)
  map_smul' r F := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      integral_const_mul]

def forward := moment (fun x => exp (-x/2) * exp x) (by fun_prop)
def backward := moment (fun x => exp (-x/2)) (by fun_prop)

abbrev Classes := Band × ℝ × ℝ

def graph (F : Band) : Classes := (F, forward F, backward F)

def pairing (X Y : Classes) : ℝ :=
  intersection X.1 Y.1 + X.2.1 * Y.2.2 + X.2.2 * Y.2.1 -
    forward X.1 * backward Y.1 - backward X.1 * forward Y.1

theorem pairing_graph (F G : Band) :
    pairing (graph F) (graph G) = intersection F G := by
  simp only [pairing, graph]
  ring

theorem pairing_symm (X Y : Classes) : pairing X Y = pairing Y X := by
  unfold pairing
  rw [intersection_symm X.1 Y.1]
  ring

theorem pairing_add (X Y Z : Classes) :
    pairing (X+Y) Z = pairing X Z + pairing Y Z := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, intersection_add, map_add]
  ring

theorem pairing_smul (r : ℝ) (X Y : Classes) :
    pairing (r • X) Y = r * pairing X Y := by
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, intersection_smul, map_smul, smul_eq_mul]
  ring

def surface : Surface where
  Cl := Classes
  zero := 0
  add := (· + ·)
  smul r X := r • X
  pair := pairing
  pair_symm := pairing_symm
  pair_add := pairing_add
  pair_smul := pairing_smul
  pair_zero Y := by simp [pairing, intersection_zero]
  F₁ := (0, 0, 1)
  F₂ := (0, 1, 0)
  F11 := by simp [pairing, intersection_zero]
  F22 := by simp [pairing, intersection_zero]
  F12 := by simp [pairing, intersection_zero]

theorem ruling₁ (X : Classes) : surface.pair X surface.F₁ = X.2.1 := by
  change pairing X (0, 0, 1) = _
  rw [pairing_symm]
  simp [pairing, intersection_zero]

theorem ruling₂ (X : Classes) : surface.pair X surface.F₂ = X.2.2 := by
  change pairing X (0, 1, 0) = _
  rw [pairing_symm]
  simp [pairing, intersection_zero]

end
end WeilF1.Geometry.Plane
