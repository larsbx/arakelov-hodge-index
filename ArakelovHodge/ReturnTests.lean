import ArakelovHodge.Concentration
import ArakelovHodge.Diagonal

/-!
# Testing scalar and first derivative corrections at the identity and return times

A translated mixed test isolates any one sample from the entire discrete set
of integral scales and their reciprocals. We test values and first derivatives in log coordinates. A geometric intersection could depend on more data.
-/

open Real Set Filter Topology MeasureTheory
open scoped CompactlySupported Convolution ContDiff
open FleetWeilCriterion (auto auto_apply auto_vanish ft_neg_half_I ft_half_I
  hasCompactSupport_of_radius)
open FleetWeilCriterion.WeilRH (probe probe_smooth probe_vanish isTestFunction_probe ft_translate)

namespace WeilF1.Geometry
noncomputable section

private theorem shift_moments {f : ℝ → ℝ} (hm : IsTestFunction f) (a : ℝ) :
    IsTestFunction (fun t => f (t - a)) := by
  constructor
  · have h := ft_neg_half_I (fun t => f (t - a))
    rw [ft_translate, ft_neg_half_I, hm.1, Complex.ofReal_zero, mul_zero] at h
    exact_mod_cast h.symm
  · have h := ft_half_I (fun t => f (t - a))
    rw [ft_translate, ft_half_I, hm.2, Complex.ofReal_zero, mul_zero] at h
    exact_mod_cast h.symm

theorem translated (a r : ℝ) (hr : 0 < r) :
    ∃ f g : T, corr f g = fun x => auto (probe r hr) (x - a) := by
  let u := probe r hr
  have hd : ContDiff ℝ ∞ u := probe_smooth hr
  have hv := probe_vanish hr
  have hm : IsTestFunction u := isTestFunction_probe hr
  let v := fun t => u (t - a)
  have dv : ContDiff ℝ ∞ v := hd.comp (contDiff_id.sub contDiff_const)
  have cv : HasCompactSupport v := by
    apply hasCompactSupport_of_radius (A := r + |a|)
    intro t ht
    apply hv
    have h := abs_add_le (t - a) a
    rw [sub_add_cancel] at h
    linarith
  let f : T := ⟨⟨⟨v, dv.continuous⟩, cv⟩, dv, shift_moments hm a⟩
  let g : T := ⟨⟨⟨u, hd.continuous⟩, hasCompactSupport_of_radius hv⟩, hd, hm⟩
  have e (x : ℝ) : corr f g x = auto u (x - a) := by
    change (v ⋆ fun y => u (-y)) x = _
    simp only [auto_apply, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub]
    have h := integral_sub_right_eq_self (fun t : ℝ => u t * u (t - (x - a))) (μ := volume) a
    simp only [sub_sub_sub_cancel_right] at h
    exact h
  exact ⟨f, g, funext e⟩

theorem localized (a r : ℝ) (hr : 0 < r) :
    ∃ f g : T, 0 < corr f g a ∧ ∀ x, 2*r < |x - a| → corr f g x = 0 := by
  obtain ⟨f, g, hfg⟩ := translated a r hr
  refine ⟨f, g, ?_, ?_⟩
  · simp only [hfg, sub_self]
    exact probe_mass hr
  · rw [hfg]
    exact fun x hx => auto_vanish (probe_vanish hr) _ hx

/-- Omitting the tangential contact makes even the real-place cutoff fail. -/
theorem missing_contact :
    ∃ f g : T, ∀ L : ℝ, ¬ Tendsto (cutoff (bulk f g) (bulk f g 0)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨f, g, hp, _⟩ := localized 0 1 one_pos
  refine ⟨f, g, fun L => ?_⟩
  rw [cutoff_bulk, bulk_on f g rationalLog_zero,
    cutoff_limit_iff (h := corr f g) (conv_contDiff f g) (conv_hasCompactSupport f g)]
  exact fun h => hp.ne h.1

/-- A discrete superset of the identity and both orientations of every prime power. -/
def samples : Set ℝ := (exp ⁻¹' range (Nat.cast : ℕ → ℝ)) ∪
  ((fun x : ℝ => -x) ⁻¹' (exp ⁻¹' range (Nat.cast : ℕ → ℝ)))

theorem samples_discrete : IsDiscrete samples := by
  have h := Nat.isClosedEmbedding_coe_real
  have hc := h.isClosed_range.preimage continuous_exp
  have hd := h.isInducing.isDiscrete_range.preimage continuous_exp.continuousOn exp_injective
  exact hd.union (hd.preimage continuous_neg.continuousOn neg_injective)
    hc (hc.preimage continuous_neg)

theorem samples_rational : samples ⊆ rationalLog := by
  have aux {x : ℝ} (hx : exp x ∈ range (Nat.cast : ℕ → ℝ)) : x ∈ rationalLog := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [Rat.cast_natCast, hn]⟩
  rintro x (hx | hx)
  · exact aux hx
  · simpa using rationalLog_neg (aux (x := -x) hx)

theorem samples_zero : (0 : ℝ) ∈ samples := Or.inl ⟨1, by simp⟩

theorem samples_return (p : Nat.Primes) (m : ℕ) :
    let x := ((m : ℝ) + 1) * log (p : ℕ)
    x ∈ samples ∧ -x ∈ samples := by
  let x := ((m : ℝ) + 1) * log (p : ℕ)
  have h : exp x ∈ range (Nat.cast : ℕ → ℝ) := by
    refine ⟨(p : ℕ) ^ (m + 1), ?_⟩
    have hp : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    unfold x
    rw [← Nat.cast_add_one, exp_nat_mul, exp_log hp, Nat.cast_pow]
  exact ⟨Or.inl h, Or.inr (show exp (- -x) ∈ range (Nat.cast : ℕ → ℝ) by simpa using h)⟩

/-- A possible first-order correction in centred log coordinates. Differentiate
the smooth correlation, never the discontinuous branch indicator. -/
def jet (d e : samples → ℝ) (f g : T) (x : samples) :=
  d x * tagged f g x + e x * deriv (corr f g) x

/-- The defect sum has finite support on each test even for unbounded weights. -/
theorem jet_summable (d e : samples → ℝ) (f g : T) :
    Summable (jet d e f g) := by
  classical
  have hc := Nat.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_exp
  have hs : IsClosed samples := hc.union (hc.preimage continuous_neg)
  have ht : HasCompactSupport (corr f g) := conv_hasCompactSupport f g
  have hf := (ht.isCompact.inter_right hs).finite (samples_discrete.mono inter_subset_right)
  have hfin : ((↑) ⁻¹' (tsupport (corr f g) ∩ samples) : Set samples).Finite :=
    hf.preimage Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
  have hn : (x : ℝ) ∉ tsupport (corr f g) :=
    fun h => hx (hfin.mem_toFinset.mpr ⟨h, x.property⟩)
  have hz : corr f g x = 0 := by
    by_contra h
    exact hn (subset_tsupport _ h)
  rw [jet, deriv_of_notMem_tsupport hn, tagged_eq f g (samples_rational x.property),
    product, weight_conv, weight]
  unfold corr at hz
  rw [hz, mul_zero, mul_zero, mul_zero, zero_add]

/-- First center the peak at a sample. Next slide the profile slightly so
that its slope there is nonzero. All other sampled germs stay zero. -/
theorem jet_rigidity (d e : samples → ℝ)
    (hd : ∀ f g : T, (∑' x : samples, jet d e f g x) = 0) :
    ∀ x, d x = 0 ∧ e x = 0 := by
  intro x
  obtain ⟨ε, hε, hs⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete samples_discrete x.property
  let r := ε / 8
  have hr : 0 < r := by unfold r; positivity
  let H := auto (probe r hr)
  have hv : ∀ t, 2*r < |t| → H t = 0 := auto_vanish (probe_vanish hr)
  have htest (z : ℝ) (hz : z ∈ Icc 0 (3*r)) :
      d x * (exp (-(x : ℝ) / 2) * H z) + e x * deriv H z = 0 := by
    let a := (x : ℝ) - z
    obtain ⟨f, g, hfg⟩ := translated a r hr
    have h := hd f g
    rw [tsum_eq_single x] at h
    · have ht : tagged f g x = exp (-(x : ℝ) / 2) * corr f g x := by
        rw [tagged_eq f g (samples_rational x.property), product, weight_conv]
        rfl
      have ha : (x : ℝ) - a = z := sub_sub_cancel _ _
      simp only [jet, ht, hfg, deriv_comp_sub_const, ha] at h
      exact h
    · intro y hy
      have heps : ε ≤ |(y : ℝ) - x| := by
        by_contra! hlt
        have hmem : (y : ℝ) ∈ Metric.ball (x : ℝ) ε ∩ samples :=
          ⟨by rwa [Metric.mem_ball, Real.dist_eq], y.property⟩
        rw [hs] at hmem
        exact hy (Subtype.ext hmem)
      have hfar : 2*r < |(y : ℝ) - a| := by
        have hh := abs_sub_le (y : ℝ) a (x : ℝ)
        rw [show a - (x : ℝ) = -z by unfold a; ring, abs_neg, abs_of_nonneg hz.1] at hh
        have hεr : ε = 8*r := by unfold r; ring
        linarith [hz.2]
      have heq : corr f g =ᶠ[𝓝 (y : ℝ)] 0 := by
        rw [hfg]
        have ho : IsOpen {t : ℝ | 2*r < |t - a|} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
        filter_upwards [ho.mem_nhds (x := (y : ℝ)) hfar] with t ht
        exact hv _ ht
      have hty : tagged f g y = exp (-(y : ℝ) / 2) * corr f g y := by
        rw [tagged_eq f g (samples_rational y.property), product, weight_conv]
        rfl
      rw [jet, hty, heq.eq_of_nhds, heq.deriv_eq]
      simp
  have hc := hasCompactSupport_of_radius (probe_vanish hr)
  have hdif := FleetWeilCriterion.auto_contDiff hc (probe_smooth hr)
  have hm : IsLocalMax H 0 :=
    Filter.Eventually.of_forall (Energy.peak (probe_smooth hr).continuous hc)
  have hp : 0 < H 0 := probe_mass hr
  have h0 := htest 0 ⟨le_rfl, by positivity⟩
  rw [hm.deriv_eq_zero, mul_zero, add_zero] at h0
  have hx := (mul_eq_zero.mp h0).resolve_right (mul_pos (exp_pos _) hp).ne'
  have h3 : 0 < 3*r := by positivity
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope H h3 hdif.continuous.continuousOn
    (hdif.differentiable (by exact_mod_cast le_top)).differentiableOn
  have h := htest z (Ioo_subset_Icc_self hz)
  rw [hx, zero_mul, zero_add, he, hv (3*r) (by rw [abs_of_pos h3]; linarith), zero_sub, sub_zero] at h
  exact ⟨hx, (mul_eq_zero.mp h).resolve_right (div_ne_zero (neg_ne_zero.mpr hp.ne') h3.ne')⟩

theorem scalar_rigidity (d : samples → ℝ)
    (hd : ∀ f g : T, (∑' x : samples, d x * tagged f g x) = 0) :
    ∀ x, d x = 0 := by
  have h : ∀ f g : T, (∑' x : samples, jet d 0 f g x) = 0 := by
    intro f g
    simpa [jet] using hd f g
  exact fun x => (jet_rigidity d 0 h x).1

/-- Once the divergent subtraction and bulk are fixed, adding finite scalar
corrections preserves the target on all mixed pairs exactly when each vanishes. -/
theorem corrected_limit_iff (d : samples → ℝ) :
    (∀ f g : T, Tendsto
      (fun ε => diagonalCut f g ε + ∑' x : samples, d x * tagged f g x)
      (𝓝[>] 0) (𝓝 (B f g))) ↔ ∀ x, d x = 0 := by
  constructor
  · intro h
    apply scalar_rigidity d
    intro f g
    have he := tendsto_nhds_unique
      ((diagonal_limit f g).add_const (∑' x : samples, d x * tagged f g x)) (h f g)
    exact add_left_cancel (he.trans (add_zero _).symm)
  · intro h f g
    simpa only [h, zero_mul, tsum_zero, add_zero] using! diagonal_limit f g

end
end WeilF1.Geometry
