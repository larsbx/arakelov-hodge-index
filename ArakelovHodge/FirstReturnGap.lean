import ArakelovHodge.LogarithmicMinorant
import ArakelovHodge.FirstReturnKernel

/-!
# Real high-moment coercivity

All forms use physical Lebesgue measure on the strip at the origin.
Only the argument of the multiplication potential is centred.
-/

open MeasureTheory Set
namespace WeilF1.LogarithmicMoments
noncomputable section

def kernelForm (K f : ℝ → ℝ) :=
  ∫ t in Icc 0 width, ∫ s in Icc 0 width, f t * f s * K |t-s|

def comparison (f : ℝ → ℝ) :=
  energy f + weighted f + kernelForm FirstReturnKernel.model f

theorem mass_nonneg (f : ℝ → ℝ) : 0 ≤ mass f :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _

theorem dist_le {t s : ℝ} (ht : t ∈ Icc 0 width) (hs : s ∈ Icc 0 width) :
    |t-s| ≤ width :=
  abs_le.mpr ⟨by linarith [ht.1,hs.2], by linarith [ht.2,hs.1]⟩

/-- Signed kernel comparison, using a uniform error off the diagonal.
The product bound is integrated twice on the same physical interval. -/
theorem kernel_lower {K J f : ℝ → ℝ} {ε : ℝ} (hf : Continuous f)
    (hε : 0 ≤ ε) (hK : Measurable K) (hJ : Continuous J)
    (h : ∀ x, 0 < x → x ≤ width → |K x - J x| ≤ ε) :
    IntegrableOn (fun t => ∫ s in Icc 0 width, f t * f s * K |t-s|) (Icc 0 width) ∧
    kernelForm J f - ε * width * mass f ≤ kernelForm K f := by
  let I := Icc 0 width
  let μ := (volume : Measure ℝ).restrict I
  let W := fun (k : ℝ → ℝ) (z : ℝ × ℝ) => f z.1 * f z.2 * k |z.1-z.2|
  let D := fun z : ℝ × ℝ => ε/2 * (f z.1^2 + f z.2^2)
  have ci (g : ℝ × ℝ → ℝ) (hg : Continuous g) : Integrable g (μ.prod μ) := by
    change Integrable g (((volume : Measure ℝ).restrict I).prod (volume.restrict I))
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj : Integrable (W J) (μ.prod μ) := ci _ (by unfold W; fun_prop)
  have hd : Integrable D (μ.prod μ) := ci _ (by unfold D; fun_prop)
  have hb : ∀ᵐ z ∂μ.prod μ, ‖W K z - W J z‖ ≤ D z := by
    have heq : μ.prod μ = (volume.prod volume).restrict (I ×ˢ I) := Measure.prod_restrict _ _
    have hn : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, z.1 ≠ z.2 := by
      rw [Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet]
      exact Filter.Eventually.of_forall fun t => by rw [ae_iff]; simp
    rw [heq]
    filter_upwards [ae_restrict_mem (μ := volume.prod volume)
      (measurableSet_Icc.prod measurableSet_Icc), ae_restrict_of_ae (μ := volume.prod volume) hn]
      with z hz hne
    have hm := h _ (abs_pos.mpr (sub_ne_zero.mpr hne)) (dist_le hz.1 hz.2)
    unfold W D
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    have hs := sq_nonneg (|f z.1| - |f z.2|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith only [mul_nonneg hε hs]
  have hi : Integrable (fun z => W K z - W J z) (μ.prod μ) :=
    hd.mono' (by
      have hm : Measurable (W K) :=
        ((hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)).mul
          (hK.comp (show Continuous (fun z : ℝ × ℝ => |z.1-z.2|) by fun_prop).measurable)
      exact hm.aestronglyMeasurable.sub hj.aestronglyMeasurable) hb
  have hk : Integrable (W K) (μ.prod μ) := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add hj
  have hle : (∫ z, W J z - D z ∂μ.prod μ) ≤ ∫ z, W K z ∂μ.prod μ := by
    apply integral_mono_ae (hj.sub hd) hk
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs] at hz
    change W J z - D z ≤ W K z
    linarith only [(abs_le.mp hz).1]
  have hmass : (∫ z, D z ∂μ.prod μ) = ε * width * mass f := by
    have hi' : Integrable (fun s => f s ^ 2) μ := (hf.pow 2).integrableOn_Icc
    have hconst (a : ℝ) : Integrable (fun _ => a) μ :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have he (a : ℝ) : (∫ _ : ℝ, a ∂μ) = width * a := by
      rw [show μ = volume.restrict (Icc 0 width) from rfl, setIntegral_const,
        Real.volume_real_Icc_of_le width_pos.le, sub_zero, smul_eq_mul]
    rw [integral_prod _ hd]
    simp only [D, integral_const_mul, integral_add (hconst _) hi', he]
    rw [integral_add (hi'.const_mul width) (hconst _), integral_const_mul, he]
    change ε / 2 * (width * mass f + width * mass f) = _
    ring
  rw [integral_sub hj hd, hmass, integral_prod _ hj, integral_prod _ hk] at hle
  exact ⟨hk.integral_prod_left, hle⟩

theorem high_gap {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hL : ∀ t ∈ Icc 0 width, ∀ s ∈ Icc 0 width, |f t-f s| ≤ L*|t-s|)
    (hm : ∀ k < 33, (∫ t in Icc 0 width, f t * t ^ k) = 0) :
    (1/10) * mass f ≤ comparison f := by
  have h₀ : (∫ t in Icc 0 width, f t) = 0 := by simpa using hm 0 (by decide)
  have hc : kernelForm (fun _ => 7/4) f = 0 := by
    simp [kernelForm, integral_mul_const, integral_const_mul, h₀]
  have hk := kernel_lower (K := FirstReturnKernel.model) (J := fun _ => 7/4) hf
    (show (0:ℝ) ≤ 3/10 by norm_num) FirstReturnKernel.model_continuous.measurable
    continuous_const (fun _ hx hb => FirstReturnKernel.model_variation hx.le hb)
  rw [hc] at hk
  unfold comparison
  linarith only [local_gap hf hL hm, hk.2, mass_nonneg f]

end
end WeilF1.LogarithmicMoments
