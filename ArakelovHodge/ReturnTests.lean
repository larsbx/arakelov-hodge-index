import ArakelovHodge.Concentration
import ArakelovHodge.Diagonal

/-!
# Testing scalar corrections at the identity and return times

A translated mixed test isolates any one sample from the entire discrete set
of integral scales and their reciprocals. This only treats scalar point
masses. A geometric intersection could depend on more data.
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

theorem localized (a r : ℝ) (hr : 0 < r) :
    ∃ f g : T, 0 < corr f g a ∧ ∀ x, 2*r < |x - a| → corr f g x = 0 := by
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
  refine ⟨f, g, ?_, fun x hx => (e x).trans (auto_vanish hv _ hx)⟩
  rw [e, sub_self]
  exact probe_mass hr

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

/-- The defect sum has finite support on each test even for unbounded weights. -/
theorem scalar_summable (d : samples → ℝ) (f g : T) :
    Summable (fun x : samples => d x * tagged f g x) := by
  classical
  have hc := Nat.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_exp
  have hs : IsClosed samples := hc.union (hc.preimage continuous_neg)
  have ht : HasCompactSupport (corr f g) := conv_hasCompactSupport f g
  have hf := (ht.isCompact.inter_right hs).finite (samples_discrete.mono inter_subset_right)
  have hfin : ((↑) ⁻¹' (tsupport (corr f g) ∩ samples) : Set samples).Finite :=
    hf.preimage Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
  have hz : corr f g x = 0 := by
    by_contra h
    exact hx (hfin.mem_toFinset.mpr ⟨subset_tsupport _ h, x.property⟩)
  rw [tagged_eq f g (samples_rational x.property), product, weight_conv, weight]
  unfold corr at hz
  rw [hz, mul_zero, mul_zero]

/-- No cancellation between different oriented samples can conceal a
scalar defect on every mixed test. Take zero weights at unused scales. -/
theorem scalar_rigidity (d : samples → ℝ)
    (hd : ∀ f g : T, (∑' x : samples, d x * tagged f g x) = 0) :
    ∀ x, d x = 0 := by
  intro x
  obtain ⟨ε, hε, hs⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete samples_discrete x.property
  obtain ⟨f, g, hp, hv⟩ := localized x (ε / 4) (by positivity)
  have he (y : samples) : tagged f g y = exp (-(y : ℝ) / 2) * corr f g y := by
    rw [tagged_eq f g (samples_rational y.property), product, weight_conv]
    rfl
  have h := hd f g
  rw [tsum_eq_single x, he] at h
  · exact (mul_eq_zero.mp h).resolve_right (mul_pos (exp_pos _) hp).ne'
  · intro y hy
    have heps : ε ≤ |(y : ℝ) - x| := by
      by_contra! hlt
      have hmem : (y : ℝ) ∈ Metric.ball (x : ℝ) ε ∩ samples :=
        ⟨by rwa [Metric.mem_ball, Real.dist_eq], y.property⟩
      rw [hs] at hmem
      exact hy (Subtype.ext hmem)
    rw [he, hv _ (by linarith), mul_zero, mul_zero]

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
