import ArakelovHodge.OrbitDescent

/-!
# N6. Translation correspondences on the log plane

The plane carries the simultaneous translation action. Its invariant
kernels are required to have compact support in the transverse direction,
not along the orbits. All kernels below are in half-density coordinates.
-/

open Real MeasureTheory Filter Set Topology
open scoped CompactlySupported Convolution ContDiff
namespace WeilF1.Geometry.Plane
noncomputable section

def bands : Submodule ℝ (ℝ → ℝ → ℝ) where
  carrier := {F | (∀ s t, F s t = F 0 (t - s)) ∧ ContDiff ℝ 1 (F 0) ∧
    HasCompactSupport (F 0)}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, contDiff_const, ?_⟩
    exact HasCompactSupport.intro (isCompact_singleton (x := (0 : ℝ))) (fun _ _ => rfl)
  add_mem' := by
    rintro F G ⟨hf, df, cf⟩ ⟨hg, dg, cg⟩
    exact ⟨fun s t => congrArg₂ (· + ·) (hf s t) (hg s t), df.add dg, cf.add cg⟩
  smul_mem' := by
    rintro r F ⟨hf, df, cf⟩
    refine ⟨fun s t => congrArg (r * ·) (hf s t), df.const_smul r, ?_⟩
    exact HasCompactSupport.intro cf.isCompact fun x hx => by
      change r * F 0 x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

abbrev Band := ↥bands

def row : Band →ₗ[ℝ] (ℝ → ℝ) where
  toFun F := F.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry (F : Band) (s t : ℝ) : F.val s t = row F (t - s) := F.property.1 s t

theorem invariant (F : Band) (a s t : ℝ) :
    F.val (a + s) (a + t) = F.val s t := by
  rw [entry, entry F s, add_sub_add_left_eq_sub]

theorem row_injective : Function.Injective row := by
  intro F G h
  apply Subtype.ext
  funext s t
  rw [entry, entry, h]

def smear (h : Coeff) : Band :=
  ⟨fun s t => h.val (t - s), fun _ _ => by simp,
    by simpa using h.property.1, by simpa using h.property.2⟩

theorem row_smear (h : Coeff) : row (smear h) = h.val := by
  funext x
  change h.val (x - 0) = h.val x
  rw [sub_zero]

theorem smooth (F : Band) : ContDiff ℝ 1 (row F) := F.property.2.1
theorem compact (F : Band) : HasCompactSupport (row F) := F.property.2.2

/-- The two rows meet over a common target. The source is displaced by x. -/
def overlap (F G : Band) (s x : ℝ) := ∫ t, F.val s t * G.val (s + x) t

def convolution (F G : Band) := row F ⋆ fun u => row G (-u)

theorem overlap_eq (F G : Band) (s x : ℝ) : overlap F G s x = convolution F G x := by
  simp only [overlap, convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, neg_sub]
  have he := integral_sub_right_eq_self (fun t : ℝ => row F t * row G (t - x)) (μ := volume) s
  rw [← he]
  congr 1
  funext t
  rw [entry, entry, sub_add_eq_sub_sub]

theorem overlap_integrable (F G : Band) (x : ℝ) :
    Integrable (fun t => F.val 0 t * G.val x t) := by
  have hc : Continuous (G.val x) := by
    have e : G.val x = fun t => row G (t-x) := funext (entry G x)
    rw [e]
    exact (smooth G).continuous.comp (continuous_id.sub continuous_const)
  exact ((smooth F).continuous.mul hc).integrable_of_hasCompactSupport (compact F).mul_right

def composed (F G : Band) : Coeff :=
  ⟨convolution F G,
    (compact F).contDiff_convolution_left (n := 1) _ (smooth F)
      ((smooth G).continuous.comp continuous_neg).locallyIntegrable,
    (compact F).convolution _ ((compact G).comp_homeomorph (Homeomorph.neg ℝ))⟩

theorem convolution_exists (F G : Band) : ConvolutionExists (row F) (fun x => row G (-x))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  (compact F).convolutionExists_left _ (smooth F).continuous
    ((smooth G).continuous.comp continuous_neg).locallyIntegrable

end
end WeilF1.Geometry.Plane
