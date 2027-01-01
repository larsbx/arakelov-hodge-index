import ArakelovHodge.MomentResidual
import ArakelovHodge.MomentLift

/-!
# Size of the finite obstruction and nontriviality of the controlled part
-/

open Module MeasureTheory
namespace WeilF1.Geometry.Plane
noncomputable section

theorem mass_pos {F : Band} (hn : F ≠ 0) : 0 < mass F := by
  obtain ⟨t, ht⟩ : ∃ t, row F t ≠ 0 := by
    by_contra! h
    exact hn (row_injective (by rw [map_zero]; exact funext h))
  simp only [mass, FleetWeilCriterion.auto_apply, sub_zero]
  have hc := (smooth F).continuous.mul (smooth F).continuous
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (compact F).mul_right)
    (fun _ => mul_self_nonneg _) (x := t) (mul_ne_zero ht ht)

namespace Cut
variable {b : ℝ} (c : Cut b) (a : ℝ)

theorem surjective : Function.Surjective (c.read a) := by
  intro y
  obtain ⟨F,hf,he⟩ := moments_onto a c.pos c.size y
  exact ⟨⟨F,hf⟩, he⟩

theorem dimension : finrank ℝ (c.Space a) = c.size := by
  unfold Space
  rw [LinearMap.range_eq_top.mpr (c.surjective a)]
  simp

theorem kernel_nonzero : ∃ F ∈ high a b c.size, 0 < defect F := by
  obtain ⟨F,hf,hm,hn⟩ := vanishing_moments_nonzero a c.pos c.size
  have hk : F ∈ high a b c.size := ⟨hf, LinearMap.mem_ker.mpr hm⟩
  exact ⟨F,hk,(mass_pos hn).trans_le (c.kernel_gap a hk)⟩

/-- The moments separate every subspace on which the defect is
nonpositive, including totally null directions. -/
theorem detects (V : Submodule ℝ Band) (hv : V ≤ strip a b)
    (hn : ∀ F ∈ V, defect F ≤ 0) :
    Function.Injective ((momentsMap c.size).comp V.subtype) := by
  intro F G he
  change momentsMap c.size F.val = momentsMap c.size G.val at he
  apply Subtype.ext
  by_contra h
  have hv' := V.sub_mem F.property G.property
  have hm : momentsMap c.size (F.val - G.val) = 0 := by rw [map_sub, he, sub_self]
  have hk : F.val - G.val ∈ high a b c.size := ⟨hv hv', LinearMap.mem_ker.mpr hm⟩
  exact (mass_pos (sub_ne_zero.mpr h)).not_ge ((c.kernel_gap a hk).trans (hn _ hv'))

theorem nonpositive_dimension (V : Submodule ℝ Band) (hv : V ≤ strip a b)
    (hn : ∀ F ∈ V, defect F ≤ 0) : FiniteDimensional ℝ V ∧ finrank ℝ V ≤ c.size := by
  have hi := c.detects a V hv hn
  have hf := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi, Fintype.card_fin] at hf
  exact ⟨FiniteDimensional.of_injective _ hi, hf⟩

end Cut
end
end WeilF1.Geometry.Plane
