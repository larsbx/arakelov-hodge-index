import ArakelovHodge.FirstPrimeReturn

/-!
# The full mixed interaction is a continuous response below log 3

The Archimedean response keeps the cancellation at zero inside the
integral. A uniform integrable majorant justifies both exchanging the
integrals and passing continuously in the evaluation point.
-/

open Real Set MeasureTheory Filter
open scoped Topology
namespace WeilF1.Geometry.Plane
noncomputable section

def archColumn (G : Band) (t x : ℝ) :=
  archTerm (fun y => row G (t - y)) x

private theorem archColumn_measurable (G : Band) :
    Measurable (fun z : ℝ × ℝ => archColumn G z.1 z.2) := by
  unfold archColumn archTerm
  have h := (smooth G).continuous.measurable
  fun_prop

private theorem archColumn_domination (G : Band) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t x : ℝ, 0 < x →
      |archColumn G t x| ≤ A * exp (-(1/2) * x) := by
  obtain ⟨Lc, hL⟩ := (smooth G).lipschitzWith_of_hasCompactSupport (compact G) (by norm_num)
  obtain ⟨M, hM⟩ := (smooth G).continuous.bounded_above_of_compact_support (compact G)
  have hM' (y : ℝ) : |row G y| ≤ M := by simpa [Real.norm_eq_abs] using hM y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  refine ⟨(2 * (Lc : ℝ) + 9 * M) / 2, by positivity, ?_⟩
  intro t x hx
  have hL' (s u : ℝ) :
      |row G (t-s) - row G (t-u)| ≤ (Lc : ℝ) * |s-u| := by
    have h := hL.dist_le_mul (t-s) (t-u)
    rwa [Real.dist_eq, Real.dist_eq, show t-s-(t-u) = -(s-u) by ring, abs_neg] at h
  have hh : (2 * (Lc : ℝ) + |row G (t-0)| + 8 * M) / 2 ≤
      (2 * (Lc : ℝ) + 9 * M) / 2 := by linarith only [hM' (t-0)]
  exact (archTerm_bound Lc.2 hL' (fun y => hM' (t-y)) hx).trans
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le)

/-- A supplied uniform bound controls the omitted segment at zero.
The value of the integrand at the endpoint itself plays no role. -/
theorem archColumn_near_zero {G : Band} {A δ : ℝ} (hA0 : 0 ≤ A) (hδ : 0 ≤ δ)
    (hA : ∀ t x, 0 < x → |archColumn G t x| ≤ A * exp (-(1/2) * x)) (t : ℝ) :
    |∫ x in (0 : ℝ)..δ, archColumn G t x| ≤ A * δ := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := δ) (C := A) (f := archColumn G t) (fun x hx => by
      rw [Set.uIoc_of_le hδ] at hx
      rw [Real.norm_eq_abs]
      apply (hA t x hx.1).trans
      exact mul_le_of_le_one_right hA0 (exp_le_one_iff.mpr (by linarith [hx.1])))
  simpa only [sub_zero, abs_of_nonneg hδ] using h

private theorem expEnvelope_int {A : ℝ} :
    IntegrableOn (fun x => A * exp (-(1/2) * x)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1/2)).const_mul A

private theorem archColumn_int (G : Band) (t : ℝ) :
    IntegrableOn (archColumn G t) (Ioi 0) := by
  obtain ⟨A, _, hA⟩ := archColumn_domination G
  apply Integrable.mono' (expEnvelope_int (A := A))
    (((archColumn_measurable G).comp measurable_prodMk_left).aestronglyMeasurable)
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hA t x hx)

def archResponse (G : Band) (t : ℝ) :=
  (log (4 * π) + eulerMascheroniConstant) * row G t +
    ∫ x in Ioi 0, archColumn G t x

theorem archResponse_continuous (G : Band) : Continuous (archResponse G) := by
  unfold archResponse
  obtain ⟨A, _, hA⟩ := archColumn_domination G
  apply ((smooth G).continuous.const_mul _).add
  refine continuous_of_dominated (bound := fun x => A * exp (-(1/2) * x)) ?_ ?_
    expEnvelope_int ?_
  · intro t
    exact ((archColumn_measurable G).comp measurable_prodMk_left).aestronglyMeasurable
  · intro t
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hA t x hx)
  · apply Eventually.of_forall
    intro x
    unfold archColumn archTerm
    have h := (smooth G).continuous
    fun_prop

theorem convolution_row (F G : Band) (x : ℝ) :
    convolution F G x = ∫ t, row F t * row G (t-x) := by
  rw [← overlap_eq F G 0]
  change (∫ t, row F t * G.val (0 + x) t) = _
  simp only [zero_add, entry G]

private theorem convolution_row_int (F G : Band) (x : ℝ) :
    Integrable (fun t => row F t * row G (t-x)) := by
  have hi := overlap_integrable F G x
  change Integrable (fun t => row F t * G.val x t) at hi
  simpa only [entry G] using hi

private theorem row_int (F : Band) : Integrable (row F) :=
  (smooth F).continuous.integrable_of_hasCompactSupport (compact F)

private theorem archColumn_pair_int (F G : Band) :
    Integrable (fun z : ℝ × ℝ => row F z.1 * archColumn G z.1 z.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  obtain ⟨A, hA0, hA⟩ := archColumn_domination G
  have hm : Measurable (fun z : ℝ × ℝ => row F z.1 * archColumn G z.1 z.2) :=
    ((smooth F).continuous.measurable.comp measurable_fst).mul (archColumn_measurable G)
  apply Integrable.mono' ((row_int F).abs.mul_prod (expEnvelope_int (A := A)))
    hm.aestronglyMeasurable
  have hμ : volume.prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := volume) univ (Ioi (0 : ℝ)))
  rw [hμ]
  refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr ?_
  exact Eventually.of_forall fun z hz => by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hA _ _ hz.2) (abs_nonneg _)

private theorem archTerm_convolution (F G : Band) (x : ℝ) :
    archTerm (convolution F G) x = ∫ t, row F t * archColumn G t x := by
  let f₁ := fun t => row F t * row G (t-x)
  let f₂ := fun t => row F t * row G (t - -x)
  let f₀ := fun t => row F t * row G t
  let c := 2 * exp (-x/2)
  let d := exp (x/2) / (exp x - exp (-x))
  have i₁ : Integrable f₁ := convolution_row_int F G x
  have i₂ : Integrable f₂ := convolution_row_int F G (-x)
  have i₀ : Integrable f₀ := by simpa only [f₀, sub_zero] using convolution_row_int F G 0
  have hc : Integrable (fun t => c * f₀ t) := i₀.const_mul c
  have hsum : (∫ t, (f₁ + f₂) t - c * f₀ t) =
      ((∫ t, f₁ t) + ∫ t, f₂ t) - c * ∫ t, f₀ t := by
    calc
      _ = (∫ t, (f₁ + f₂) t) - ∫ t, c * f₀ t := integral_sub (i₁.add i₂) hc
      _ = _ := by rw [integral_add' i₁ i₂, integral_const_mul]
  have h₀ : convolution F G 0 = ∫ t, f₀ t := by
    simpa only [f₀, sub_zero] using convolution_row F G 0
  change (convolution F G x + convolution F G (-x) - c * convolution F G 0) *
    exp (x/2) / (exp x - exp (-x)) = _
  rw [h₀, convolution_row F G x, convolution_row F G (-x)]
  calc
    _ = d * (∫ t, (f₁ + f₂) t - c * f₀ t) := by
      rw [hsum]
      dsimp only [d, f₁, f₂]
      ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [d, f₁, f₂, f₀, Pi.add_apply, c, archColumn, archTerm, sub_zero]
        ring

theorem archResponse_rep (F G : Band) :
    weilArchimedean (convolution F G) = ∫ t, row F t * archResponse G t := by
  have h0 := convolution_row_int F G 0
  simp only [sub_zero] at h0
  have hswap : (∫ t, row F t * ∫ x in Ioi 0, archColumn G t x) =
      ∫ x in Ioi 0, ∫ t, row F t * archColumn G t x := by
    simpa only [integral_const_mul] using integral_integral_swap
      (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t x => row F t * archColumn G t x) (archColumn_pair_int F G)
  have hi : Integrable (fun t => row F t * ∫ x in Ioi 0, archColumn G t x) := by
    simpa only [integral_const_mul] using (archColumn_pair_int F G).integral_prod_left
  rw [weilArchimedean_eq, convolution_row F G 0]
  simp only [sub_zero]
  simp_rw [archTerm_convolution, archResponse, mul_add,
    show ∀ t, row F t * ((log (4*π) + eulerMascheroniConstant) * row G t) =
      (log (4*π) + eulerMascheroniConstant) * (row F t * row G t) from fun _ => by ring]
  rw [integral_add (h0.const_mul _) hi, integral_const_mul, hswap]

private def exteriorPrimitive (x : ℝ) :=
  log (1 - exp (-x)) - log (1 + exp (-x))

private theorem exteriorPrimitive_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt exteriorPrimitive (2 / (exp x - exp (-x))) x := by
  have hs : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have ht : 0 < 1 + exp (-x) := by positivity
  have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have h := (((hasDerivAt_const x (1 : ℝ)).sub he).log hs.ne').sub
    (((hasDerivAt_const x (1 : ℝ)).add he).log ht.ne')
  unfold exteriorPrimitive
  convert h using 1 <;> try rfl
  dsimp
  change 2 / (exp x - exp (-x)) =
    (0 - -exp (-x)) / (1 - exp (-x)) - (0 + -exp (-x)) / (1 + exp (-x))
  have heq : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hden : exp x - exp (-x) ≠ 0 :=
    (sub_pos.mpr (exp_lt_exp.mpr (by linarith))).ne'
  field_simp [hden, hs.ne', ht.ne']
  nlinarith only [heq]

private theorem exteriorIntegral {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi b, 2 / (exp x - exp (-x))) = - exteriorPrimitive b := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hminus : Tendsto (fun t : ℝ => 1 - exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he
  have hplus : Tendsto (fun t : ℝ => 1 + exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add he
  have hlim : Tendsto exteriorPrimitive atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => log (1 - exp (-x)) - log (1 + exp (-x))) atTop (𝓝 0)
    simpa only [Real.log_one, sub_self, Function.comp_apply] using
      ((continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hminus).sub
        ((continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hplus)
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => exteriorPrimitive_deriv (hb.trans_le hx))
    (fun x hx => div_nonneg (by norm_num)
      (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [hx.out])))) hlim

/-- Beyond the strip width, both shifts vanish. Integrate that entire
Archimedean tail exactly, leaving only a bounded interval to enclose. -/
theorem archResponse_bounded {a b t : ℝ} {G : Band} (hb : 0 < b)
    (hg : G ∈ strip a b) (ht : t ∈ Icc a (a+b)) :
    archResponse G t =
      (log (4 * π) + eulerMascheroniConstant +
        (log (1 - exp (-b)) - log (1 + exp (-b)))) * row G t +
        ∫ x in (0 : ℝ)..b, archColumn G t x := by
  have he (x : ℝ) (hx : x ∈ Ioi b) :
      archColumn G t x = -row G t * (2 / (exp x - exp (-x))) := by
    have hp : t-x ∉ Icc a (a+b) := fun h => by linarith [h.1, ht.2, hx.out]
    have hn : t - -x ∉ Icc a (a+b) := fun h => by linarith [h.2, ht.1, hx.out]
    have hh : exp (-x/2) * exp (x/2) = 1 := by
      rw [← exp_add, show -x/2+x/2 = 0 by ring, exp_zero]
    unfold archColumn archTerm
    dsimp only
    rw [hg _ hp, hg _ hn, sub_zero, zero_add, zero_sub]
    rw [show -(2 * exp (-x/2) * row G t) * exp (x/2) =
      -(2 * row G t) * (exp (-x/2) * exp (x/2)) by ring, hh, mul_one]
    ring
  have htail : (∫ x in Ioi b, archColumn G t x) = row G t * exteriorPrimitive b := by
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, exteriorIntegral hb]
    ring
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (archColumn_int G t) hb.le
  rw [htail] at hsplit
  unfold archResponse exteriorPrimitive at *
  linarith only [hsplit, show
    (log (4 * π) + eulerMascheroniConstant + (log (1 - exp (-b)) - log (1 + exp (-b)))) *
        row G t =
      (log (4 * π) + eulerMascheroniConstant) * row G t +
        row G t * (log (1 - exp (-b)) - log (1 + exp (-b))) by ring]

/-- The regular kernel left after removing the logarithmic singularity. -/
def archRegularKernel (x : ℝ) :=
  exp (x/2) / (exp x - exp (-x)) - 1 / (2*x)

/-- Separate the symmetric divided difference before integration. -/
theorem archColumn_split (G : Band) (t x : ℝ) :
    archColumn G t x =
      (row G (t-x) + row G (t+x) - 2 * row G t) / (2*x) +
      (row G (t-x) + row G (t+x)) * archRegularKernel x +
      row G t * (1/x - 2 / (exp x - exp (-x))) := by
  have he : exp (-x/2) * exp (x/2) = 1 := by
    rw [← exp_add, show -x/2+x/2 = 0 by ring, exp_zero]
  simp only [archColumn, archTerm, archRegularKernel, sub_neg_eq_add, sub_zero]
  rw [show (row G (t-x) + row G (t+x) - 2 * exp (-x/2) * row G t) * exp (x/2) =
      (row G (t-x) + row G (t+x)) * exp (x/2) -
        2 * row G t * (exp (-x/2) * exp (x/2)) by ring, he, mul_one]
  rw [show 1 / x = 2 * (1 / (2*x)) by rw [mul_comm 2 x, div_mul_eq_div_div]; ring]
  ring

private theorem exteriorDifference_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ 1/x - 2 / (exp x - exp (-x)) := by
  have hd : 0 < exp x - exp (-x) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have hm : Monotone (fun t : ℝ => sinh t - t) :=
    monotone_of_hasDerivAt_nonneg
      (fun t => (hasDerivAt_sinh t).sub (hasDerivAt_id t))
      (fun t => sub_nonneg.mpr (one_le_cosh t))
  have hl := hm hx.le
  rw [sub_nonneg, div_le_div_iff₀ hd hx]
  simp only [sinh_zero, sub_self, sinh_eq] at hl
  linarith

private theorem exteriorDifference_tendsto :
    Tendsto (fun x : ℝ => log x - exteriorPrimitive x) (𝓝[>] 0) (𝓝 (log 2)) := by
  have hs : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 := by
    have he : HasDerivAt (fun x : ℝ => exp (-x)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub he using 1 <;> norm_num
  have hu : Tendsto (fun x : ℝ => (1 - exp (-x))/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using hs.tendsto_slope_zero_right
  have hv : Tendsto (fun x : ℝ => 1 + exp (-x)) (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous (fun x : ℝ => 1 + exp (-x)) := by fun_prop
    have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    norm_num at ht
    exact ht
  have ht : Tendsto (fun x : ℝ => log (1 + exp (-x)) - log ((1 - exp (-x))/x))
      (𝓝[>] 0) (𝓝 (log 2)) := by
    simpa only [Function.comp_apply, log_one, sub_zero] using
      ((continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hv).sub
        ((continuousAt_log one_ne_zero).tendsto.comp hu)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hp : 0 < x := hx
  have hd : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp))
  rw [exteriorPrimitive, log_div hd.ne' hp.ne']
  ring

/-- Integrate the scalar correction and cancel the logarithm from the
Archimedean tail. -/
theorem arch_scalar_integral {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => 1/x - 2 / (exp x - exp (-x))) volume 0 b ∧
    (log (1 - exp (-b)) - log (1 + exp (-b))) +
      (∫ x in (0 : ℝ)..b, 1/x - 2 / (exp x - exp (-x))) = log (b/2) := by
  let f := fun x : ℝ => log x - exteriorPrimitive x
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f (1/x - 2 / (exp x - exp (-x))) x := by
    convert (hasDerivAt_log hx.ne').sub (exteriorPrimitive_deriv hx) using 1 <;>
      simp [f, one_div]
  let g := Function.update f 0 (log 2)
  have hg : ContinuousOn g (Icc 0 b) := by
    rw [show g = Function.update f 0 (log 2) from rfl, continuousOn_update_iff]
    refine ⟨?_, fun _ => ?_⟩
    · intro x hx
      exact (hd (lt_of_le_of_ne hx.1.1 (fun h => hx.2 (by simp [h])))).continuousAt.continuousWithinAt
    · apply exteriorDifference_tendsto.mono_left
      apply nhdsWithin_mono
      intro x hx
      exact lt_of_le_of_ne hx.1.1 (fun h => hx.2 (by simp [h]))
  have hd' (x : ℝ) (hx : x ∈ Ioo 0 b) :
      HasDerivAt g (1/x - 2 / (exp x - exp (-x))) x := by
    apply (hd hx.1).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx.1] with t ht
    exact Function.update_of_ne (ne_of_gt ht) ..
  have hi : IntervalIntegrable (fun x : ℝ => 1/x - 2 / (exp x - exp (-x))) volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg hg hd'
      (fun _ hx => exteriorDifference_nonneg hx.1)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hg hd' hi,
    log_div hb.ne' (by norm_num)]
  simp only [g, Function.update_of_ne hb.ne', Function.update_self, f, exteriorPrimitive]
  ring

theorem arch_scalar_split {b : ℝ} (hb : 0 < b) :
    (log (1 - exp (-b)) - log (1 + exp (-b))) +
      (∫ x in (0 : ℝ)..b, 1/x - 2 / (exp x - exp (-x))) = log (b/2) :=
  (arch_scalar_integral hb).2

def rulingResponse (G : Band) (t : ℝ) :=
  (exp (-t/2) * exp t) * backward G + exp (-t/2) * forward G

theorem rulingResponse_rep (F G : Band) :
    (∫ t, row F t * rulingResponse G t) =
      forward F * backward G + backward F * forward G := by
  have h₁ : Integrable (fun t => row F t * (exp (-t/2) * exp t)) :=
    ((smooth F).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (compact F).mul_right
  have h₂ : Integrable (fun t => row F t * exp (-t/2)) :=
    ((smooth F).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (compact F).mul_right
  simp_rw [rulingResponse, mul_add,
    show ∀ t, row F t * ((exp (-t/2) * exp t) * backward G) =
      (row F t * (exp (-t/2) * exp t)) * backward G from fun _ => by ring,
    show ∀ t, row F t * (exp (-t/2) * forward G) =
      (row F t * exp (-t/2)) * forward G from fun _ => by ring]
  erw [integral_add (h₁.mul_const _) (h₂.mul_const _), integral_mul_const, integral_mul_const]
  rfl

def fullResponse (G : Band) (t : ℝ) :=
  rulingResponse G t - archResponse G t - firstResponse G t

theorem fullResponse_continuous (G : Band) : Continuous (fullResponse G) := by
  unfold fullResponse
  exact (((show Continuous (rulingResponse G) by unfold rulingResponse; fun_prop).sub
    (archResponse_continuous G)).sub (firstResponse_continuous G))

/-- One response covers both benchmark regimes. Below log 2 its prime
part vanishes on the strip, by support. -/
theorem fullResponse_rep {a b : ℝ} {F G : Band} (hf : F ∈ strip a b)
    (hg : G ∈ strip a b) (hb : b < log 3) :
    interaction F G = ∫ t, row F t * fullResponse G t := by
  have hi (f : ℝ → ℝ) (h : Continuous f) : Integrable (fun t => row F t * f t) :=
    ((smooth F).continuous.mul h).integrable_of_hasCompactSupport (compact F).mul_right
  have hr : Continuous (rulingResponse G) := by unfold rulingResponse; fun_prop
  have ha := hi _ (archResponse_continuous G)
  have hp := hi _ (firstResponse_continuous G)
  simp_rw [fullResponse, mul_sub]
  erw [integral_sub ((hi _ hr).sub ha) hp, integral_sub (hi _ hr) ha]
  rw [rulingResponse_rep, ← archResponse_rep, ← primeSum_first_response hf hg hb,
    interaction, intersection_eq]
  unfold K
  ring

end
end WeilF1.Geometry.Plane
