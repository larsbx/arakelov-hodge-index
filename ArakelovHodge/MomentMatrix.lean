import ArakelovHodge.MomentIndex
import ArakelovHodge.MomentReduction

/-!
# One exact finite-dimensional obstruction for each bounded strip

The entries involve infima over full fibres, not an arbitrary selection
of one band per coordinate. Their signs are not assumed here.
-/

open Polynomial Matrix Module
namespace WeilF1.Geometry.Plane
noncomputable section

theorem interaction_add (F G H : Band) :
    interaction (F+G) H = interaction F H + interaction G H := by
  simp only [interaction, map_add, intersection_add]
  ring

theorem interaction_smul (r : ℝ) (F G : Band) :
    interaction (r • F) G = r * interaction F G := by
  simp only [interaction, map_smul, smul_eq_mul, intersection_smul]
  ring

theorem polar_defect (F G : Band) : QuadraticMap.polar defect F G = 2 * interaction F G := by
  have h := quadratic F G 1
  rw [one_smul] at h
  rw [QuadraticMap.polar]
  linarith

def defectForm : QuadraticForm ℝ Band :=
  QuadraticMap.ofPolar defect
    (fun r F => by
      have h := quadratic F 0 r
      have hz : interaction F 0 = 0 := by
        simp [interaction, intersection_symm F 0, intersection_zero]
      have hd : defect 0 = 0 := by simp [defect, intersection_zero]
      rw [add_zero, hd, hz] at h
      rw [h, smul_eq_mul]
      ring)
    (fun F G H => by simp only [polar_defect, interaction_add, mul_add])
    (fun r F G => by rw [polar_defect, polar_defect, interaction_smul, smul_eq_mul]; ring)

structure Cut (b : ℝ) where
  pos : 0 < b
  poly : ℝ[X]
  below : Below b poly
  large : charge b ≤ weightIntegral b poly

def cutFor {b : ℝ} (hb : 0 < b) : Cut b :=
  let h := large_minorant hb (charge b)
  ⟨hb, h.choose, h.choose_spec.1, h.choose_spec.2⟩

theorem matrix_iff {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (e : Basis (Fin d) ℝ E) (Q : QuadraticForm ℝ E) :
    (Q.toMatrix e).PosSemidef ↔ ∀ y, 0 ≤ Q y := by
  have he (z : Fin d → ℝ) : star z ⬝ᵥ ((Q.toMatrix e) *ᵥ z) = Q (e.equivFun.symm z) := by
    rw [star_trivial]
    exact (dotProduct_toMatrix₂_mulVec e e Q.associated z z).trans
      (Q.associated_eq_self_apply ℝ _)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h y
    have ht := h.2 (e.equivFun y)
    rwa [he, LinearEquiv.symm_apply_apply] at ht
  · intro h
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Q.isSymm_toMatrix e), fun z => ?_⟩
    rw [he]
    exact h _

namespace Cut
variable {b : ℝ} (c : Cut b) (a : ℝ)

def size := c.poly.natDegree + 1

def read : ↥(strip a b) →ₗ[ℝ] (Fin c.size → ℝ) :=
  (momentsMap c.size).comp (strip a b).subtype

abbrev Space := ↥(LinearMap.range (c.read a))

theorem dimension_le : finrank ℝ (c.Space a) ≤ c.size := by
  have h := (LinearMap.range (c.read a)).finrank_le
  rwa [finrank_pi, Fintype.card_fin] at h

/-- Fixing the moments fixes the polynomial correction, even away from
the zero fibre. Thus no fibre has infimum minus infinity. -/
def reduction : FibreReduction.Data (↥(strip a b)) (c.Space a) where
  q := defectForm.comp (strip a b).subtype
  proj := (c.read a).rangeRestrict
  onto := (c.read a).surjective_rangeRestrict
  bounded y := by
    obtain ⟨G, rfl⟩ := (c.read a).surjective_rangeRestrict y
    refine ⟨-polyPair c.poly G.val G.val, ?_⟩
    rintro _ ⟨F, he, rfl⟩
    have hm : momentsMap c.size F.val = momentsMap c.size G.val := congrArg Subtype.val he
    have h := corrected_index c.pos c.below c.large F.property
    rw [polyPair_factors hm c.poly (Nat.lt_succ_self _)] at h
    change -polyPair c.poly G.val G.val ≤ defect F.val
    linarith only [h, mass_nonneg F.val]

def matrix := (c.reduction a).reduced.toMatrix (Module.finBasis ℝ (c.Space a))

theorem psd_iff : (c.matrix a).PosSemidef ↔ ∀ F ∈ strip a b, 0 ≤ defect F := by
  rw [matrix, matrix_iff, ← (c.reduction a).nonneg_iff]
  exact ⟨fun h F hf => h ⟨F,hf⟩, fun h F => h _ F.property⟩

theorem fibre_infimum (y : c.Space a) :
    IsGLB {r | ∃ F : ↥(strip a b), (c.read a).rangeRestrict F = y ∧ defect F.val = r}
      ((c.reduction a).reduced y) := (c.reduction a).glb y

end Cut

/-- A countable exhaustion. The matrices are defined variationally. -/
def centredMatrix (n : ℕ) :=
  (cutFor (show 0 < 2 * ((n : ℝ)+1) by positivity)).matrix (-((n : ℝ)+1))

theorem matrices_iff : (∀ n, (centredMatrix n).PosSemidef) ↔ ∀ F, 0 ≤ defect F := by
  constructor
  · intro h F
    obtain ⟨r, hr⟩ := exists_bound (compact F)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hh := h n
    rw [centredMatrix, Cut.psd_iff] at hh
    apply hh F
    intro t ht
    apply hr
    exact lt_of_not_ge fun hs => ht (by constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2])
  · intro h n
    rw [centredMatrix, Cut.psd_iff]
    exact fun F _ => h F

theorem extension_iff_matrices {R : ℝ} (hr : Narrow R) :
    ExtensionBound R ↔ ∀ n, (centredMatrix n).PosSemidef :=
  (extension_iff hr).trans matrices_iff.symm

theorem sections_iff_matrices : Nonempty surface.Sections ↔ ∀ n, (centredMatrix n).PosSemidef := by
  obtain ⟨R,hr⟩ := narrow_exists
  exact (sections_iff_extension hr).trans (extension_iff_matrices hr)

end
end WeilF1.Geometry.Plane
