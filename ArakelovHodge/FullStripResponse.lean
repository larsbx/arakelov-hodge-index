import ArakelovHodge.FirstPrimeReturn

/-!
# The full mixed interaction is a continuous response below log 3

The Archimedean response keeps the cancellation at zero inside the
integral. A uniform integrable majorant justifies both exchanging the
integrals and passing continuously in the evaluation point.
-/

open Real Set MeasureTheory Filter
namespace WeilF1.Geometry.Plane
noncomputable section

private def archColumn (G : Band) (t x : ℝ) :=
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
  exact (archTerm_bound Lc.2 hL' (fun y => hM' (t-y)) hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [hM' (t-0)]) (exp_pos _).le)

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

private theorem convolution_row (F G : Band) (x : ℝ) :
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
  unfold archTerm archColumn
  simp only [sub_zero, convolution_row]
  simp_rw [show ∀ t : ℝ,
    row F t * ((row G (t-x) + row G (t - -x) - 2 * exp (-x/2) * row G t) *
      exp (x/2) / (exp x - exp (-x))) =
    (exp (x/2) / (exp x - exp (-x))) *
      ((row F t * row G (t-x) + row F t * row G (t - -x)) -
        (2 * exp (-x/2)) * (row F t * row G t)) from fun _ => by ring]
  have h0 := convolution_row_int F G 0
  simp only [sub_zero] at h0
  rw [integral_const_mul, integral_sub ((convolution_row_int F G x).add
    (convolution_row_int F G (-x))) (h0.const_mul _),
    integral_add (convolution_row_int F G x) (convolution_row_int F G (-x)),
    integral_const_mul]
  ring

theorem archResponse_rep (F G : Band) :
    weilArchimedean (convolution F G) = ∫ t, row F t * archResponse G t := by
  have h0 := convolution_row_int F G 0
  simp only [sub_zero] at h0
  have hswap : (∫ t, row F t * ∫ x in Ioi 0, archColumn G t x) =
      ∫ x in Ioi 0, ∫ t, row F t * archColumn G t x := by
    simpa only [integral_const_mul] using integral_integral_swap (archColumn_pair_int F G)
  have hi : Integrable (fun t => row F t * ∫ x in Ioi 0, archColumn G t x) := by
    simpa only [integral_const_mul] using (archColumn_pair_int F G).integral_prod_left
  rw [weilArchimedean_eq, convolution_row F G 0]
  simp only [sub_zero]
  simp_rw [archTerm_convolution, archResponse, mul_add,
    show ∀ t, row F t * ((log (4*π) + eulerMascheroniConstant) * row G t) =
      (log (4*π) + eulerMascheroniConstant) * (row F t * row G t) from fun _ => by ring]
  rw [integral_add (h0.const_mul _) hi, integral_const_mul, hswap]

def rulingResponse (G : Band) (t : ℝ) :=
  (exp (-t/2) * exp t) * backward G + exp (-t/2) * forward G

private theorem rulingResponse_rep (F G : Band) :
    (∫ t, row F t * rulingResponse G t) =
      forward F * backward G + backward F * forward G := by
  have h₁ : Integrable (fun t => row F t * (exp (-t/2) * exp t)) :=
    ((smooth F).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (compact F).mul_right
  have h₂ : Integrable (fun t => row F t * exp (-t/2)) :=
    ((smooth F).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (compact F).mul_right
  simp_rw [rulingResponse, mul_add, ← mul_assoc]
  rw [integral_add (h₁.mul_const _) (h₂.mul_const _), integral_mul_const, integral_mul_const] <;> rfl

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
  rw [integral_sub ((hi _ hr).sub ha) hp, integral_sub (hi _ hr) ha, rulingResponse_rep,
    ← archResponse_rep, ← primeSum_first_response hf hg hb, interaction, intersection_eq]
  unfold K
  ring

end
end WeilF1.Geometry.Plane
