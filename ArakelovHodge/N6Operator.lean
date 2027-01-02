import ArakelovHodge.FirstReturnTransfer

/-!
# Real operator for the comparison

The divided difference is bounded on the strip. Swapping integration variables
identifies its quadratic form with the energy and proves symmetry.
-/

open MeasureTheory Set
namespace WeilF1.LogarithmicMoments.Operator
noncomputable section

abbrev I := Icc (0:ℝ) width
abbrev μ := (volume : Measure ℝ).restrict I

def dd (g : ℝ → ℝ) (t s : ℝ) := (g t - g s) / (2*|t-s|)
def ker (g : ℝ → ℝ) (t s : ℝ) := FirstReturnKernel.model |t-s| * g s
def flux (g : ℝ → ℝ) (t s : ℝ) := dd g t s + ker g t s
def T (g : ℝ → ℝ) (t : ℝ) := (∫ s, flux g t s ∂μ) + weight t * g t
def form (f g : ℝ → ℝ) := pairing f (T g)

theorem lip {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ I, ∀ s ∈ I, |g t-g s| ≤ L*|t-s| := by
  obtain ⟨L,hL⟩ := (show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨L,(norm_nonneg _).trans (hL 0 ⟨le_rfl,width_pos.le⟩),fun t ht s hs => ?_⟩
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hg.differentiable one_ne_zero x) hL (convex_Icc _ _) hs ht

theorem dd_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ L, ∀ t ∈ I, ∀ s ∈ I, ‖dd g t s‖ ≤ L := by
  obtain ⟨L,h₀,h⟩ := lip hg
  refine ⟨L/2,fun t ht s hs => ?_⟩
  rw [Real.norm_eq_abs,dd]
  by_cases he : t = s
  · simp [he]; positivity
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*|t-s|),
    div_le_iff₀ (by positivity : 0 < 2*|t-s|)]
  linarith only [h t ht s hs]

theorem ker_cont {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : Continuous (ker g t) :=
  (FirstReturnKernel.model_continuous.comp (continuous_const.sub continuous_id).abs).mul hg

theorem dd_int {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {t : ℝ} (ht : t ∈ I) :
    Integrable (dd g t) μ := by
  obtain ⟨L,hL⟩ := dd_bound hg
  have hc := hg.continuous
  apply Integrable.mono' (integrableOn_const (C := L) isCompact_Icc.measure_ne_top)
    (by apply Measurable.aestronglyMeasurable; unfold dd; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
  exact hL t ht s hs

theorem flux_int {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {t : ℝ} (ht : t ∈ I) :
    Integrable (flux g t) μ :=
  (dd_int hg ht).add (ker_cont hg.continuous t).integrableOn_Icc

def D (f g : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * dd g z.1 z.2
def K (f g : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * ker g z.1 z.2
def W (f g : ℝ → ℝ) (t : ℝ) := (f t * g t)*weight t

variable {f g : ℝ → ℝ}

theorem dInt (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Integrable (D f g) (μ.prod μ) := by
  obtain ⟨L,hL⟩ := dd_bound hg
  have hc := hf.continuous
  have hc' := hg.continuous
  obtain ⟨M,hM⟩ := (show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  unfold μ
  rw [Measure.prod_restrict]
  apply Integrable.mono' (integrableOn_const (C := M*L)
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top)
    (by apply Measurable.aestronglyMeasurable; unfold D dd; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume.prod volume)
    (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  rw [D,norm_mul]
  exact mul_le_mul (hM _ hz.1) (hL _ hz.1 _ hz.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hM _ hz.1))

theorem kInt (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Integrable (K f g) (μ.prod μ) := by
  have hc : Continuous (K f g) := (hf.continuous.comp continuous_fst).mul
    ((FirstReturnKernel.model_continuous.comp (continuous_fst.sub continuous_snd).abs).mul
      (hg.continuous.comp continuous_snd))
  unfold μ
  rw [Measure.prod_restrict]
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem wInt (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : Integrable (W f g) μ := by
  have hc := hf.continuous.mul hg.continuous
  obtain ⟨M,hM⟩ := (show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  apply Integrable.bdd_mul weight_int hc.aestronglyMeasurable (c := M)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact hM t ht

theorem form_eval (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Integrable (fun t => f t * T g t) μ ∧
    form f g = (∫ z, D f g z ∂μ.prod μ) + (∫ z, K f g z ∂μ.prod μ) + ∫ t, W f g t ∂μ := by
  have ha := dInt hf hg
  have hb := kInt hf hg
  have hc := wInt hf hg
  have he : (fun t => f t * T g t) =ᵐ[μ] fun t =>
      (∫ s, D f g (t,s) ∂μ) + (∫ s, K f g (t,s) ∂μ) + W f g t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    unfold T flux D K W
    dsimp only
    rw [integral_add (dd_int hg ht) (ker_cont hg.continuous t).integrableOn_Icc,
      integral_const_mul,integral_const_mul]
    ring
  have hd := ha.integral_prod_left
  have hk := hb.integral_prod_left
  refine ⟨((hd.add hk).add hc).congr he.symm, ?_⟩
  change (∫ t, f t * T g t ∂μ) = _
  rw [integral_congr_ae he]
  erw [integral_add (hd.add hk) hc, integral_add hd hk, integral_prod _ ha, integral_prod _ hb]

theorem symmetric (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : form f g = form g f := by
  have hd (u v : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
      2 * (∫ z, D u v z ∂μ.prod μ) =
      ∫ z, D u v z + D u v z.swap ∂μ.prod μ := by
    erw [integral_add (dInt hu hv) (dInt hu hv).swap, integral_prod_swap, two_mul]
  have he : (∫ z, D f g z ∂μ.prod μ) = ∫ z, D g f z ∂μ.prod μ := by
    apply mul_left_cancel₀ (two_ne_zero' ℝ)
    rw [hd f g hf hg, hd g f hg hf]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    rintro ⟨t,s⟩
    simp only [D,dd,Prod.swap_prod_mk,abs_sub_comm s t]
    ring
  have hk : (∫ z, K f g z ∂μ.prod μ) = ∫ z, K g f z ∂μ.prod μ := by
    rw [← integral_prod_swap (K g f)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    rintro ⟨t,s⟩
    simp only [K,ker,Prod.swap_prod_mk,abs_sub_comm s t]
    ring
  rw [(form_eval hf hg).2,(form_eval hg hf).2, he, hk]
  simp only [W,mul_comm]

theorem diag (hf : ContDiff ℝ 1 f) : comparison f = form f f := by
  have hd := dInt hf hf
  have hs : Integrable (fun z => D f f z + D f f z.swap) (μ.prod μ) := hd.add hd.swap
  have he (t s : ℝ) : (f t-f s)^2/|t-s| = 2*(D f f (t,s) + D f f (t,s).swap) := by
    simp only [D,dd,Prod.swap_prod_mk,abs_sub_comm s t]
    ring
  have h₁ : energy f = ∫ z, D f f z ∂μ.prod μ := by
    unfold energy
    simp_rw [he,integral_const_mul]
    change 2 * (∫ t, ∫ s, D f f (t,s) + D f f (t,s).swap ∂μ ∂μ) / 4 = _
    erw [← integral_prod _ hs,integral_add hd hd.swap, integral_prod_swap]
    ring
  have h₂ : kernelForm FirstReturnKernel.model f = ∫ z, K f f z ∂μ.prod μ := by
    rw [integral_prod _ (kInt hf hf)]
    simp only [K,ker,μ,I,kernelForm,mul_assoc,mul_comm]
  rw [comparison,h₁,h₂,(form_eval hf hf).2]
  simp only [weighted,W,μ,I,pow_two,add_right_comm]

theorem add_first {h : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ 1 h) : form (f + g) h = form f h + form g h := by
  simp only [form,pairing, Pi.add_apply,add_mul]
  exact integral_add (form_eval hf hh).1 (form_eval hg hh).1

theorem expand {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    comparison (u + v) = form v v + 2*form u v + comparison u := by
  have huv : ContDiff ℝ 1 (u + v) := hu.add hv
  rw [diag huv,add_first hu hv huv,symmetric hu huv,
    symmetric hv huv,add_first hu hv hu,add_first hu hv hv,symmetric hv hu,diag hu]
  ring

theorem T_sum {ι : Type} (s : Finset ι) (a : ι → ℝ) (v : ι → ℝ → ℝ)
    (hv : ∀ i, ContDiff ℝ 1 (v i)) {t : ℝ} (ht : t ∈ I) :
    T (fun x => ∑ i ∈ s, a i * v i x) t = ∑ i ∈ s, a i * T (v i) t := by
  have he (y : ℝ) : flux (fun x => ∑ i ∈ s, a i * v i x) t y =
      ∑ i ∈ s, a i * flux (v i) t y := by
    simp only [flux,dd,ker,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold T
  simp_rw [he]
  rw [integral_finsetSum s (fun i _ => (flux_int (hv i) ht).const_mul (a i)),
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  ring

theorem T_const {t : ℝ} (ht : t ∈ I) (c : ℝ) (hg : ContDiff ℝ 1 g) :
    T (fun x => c * g x) t = c * T g t := by
  simpa using T_sum ({0} : Finset ℕ) (fun _ => c) (fun _ => g) (fun _ => hg) ht

end
end WeilF1.LogarithmicMoments.Operator
