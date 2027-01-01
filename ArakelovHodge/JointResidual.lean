import ArakelovHodge.ColumnCertificate

/-!
# Retain the correlations between residual columns

Subtract polynomials annihilated by the moment kernel before taking the
squared norm of the combined response. The resulting Gram form keeps the
off-diagonal terms and allows cancellation.
-/

open Matrix MeasureTheory Polynomial Set
open FleetWeilCriterion (auto_apply)
namespace WeilF1.Geometry.Plane
noncomputable section

def responseGram {n : ℕ} (a b : ℝ) (r : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Icc a (a+b), r i t * r j t

theorem integral_response_mul {n : ℕ} (a b : ℝ) (r : Fin n → ℝ → ℝ)
    (hr : ∀ i, Continuous (r i)) (x : Fin n → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in Icc a (a+b), (∑ i, x i * r i t) * f t) =
      x ⬝ᵥ (fun i => ∫ t in Icc a (a+b), r i t * f t) := by
  have hi (i : Fin n) : IntegrableOn (fun t => x i * (r i t * f t)) (Icc a (a+b)) := by
    exact (((hr i).mul hf).integrableOn_Icc).const_mul _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (μ := volume.restrict (Icc a (a+b))) Finset.univ
    (f := fun i t => x i * (r i t * f t)) (fun i _ => hi i)]
  simp only [dotProduct, integral_const_mul]

theorem responseGram_sq {n : ℕ} (a b : ℝ) (r : Fin n → ℝ → ℝ)
    (hr : ∀ i, Continuous (r i)) (x : Fin n → ℝ) :
    x ⬝ᵥ (responseGram a b r *ᵥ x) =
      ∫ t in Icc a (a+b), (∑ i, x i * r i t)^2 := by
  let R := fun t => ∑ i, x i * r i t
  have hR : Continuous R := continuous_finsetSum _ fun i _ => continuous_const.mul (hr i)
  simp_rw [pow_two]
  change _ = ∫ t in Icc a (a+b), R t * R t
  rw [integral_response_mul a b r hr x hR]
  congr 1
  funext i
  rw [show (fun t => r i t * R t) = fun t => R t * r i t from funext fun _ => mul_comm _ _]
  rw [integral_response_mul a b r hr x (hr i)]
  change (∑ j, (∫ t in Icc a (a+b), r i t * r j t) * x j) = _
  simp only [dotProduct, mul_comm]

/-- A correlated model of the response retains its Gram matrix. The
pointwise error is charged separately with a positive Young parameter. -/
theorem responseGram_model_bound {n : ℕ} (a : ℝ) {b η : ℝ}
    (hb : 0 ≤ b) (hη : 0 < η) (r u : Fin n → ℝ → ℝ)
    (hr : ∀ i, Continuous (r i)) (hu : ∀ i, Continuous (u i))
    (ε : Fin n → ℝ)
    (he : ∀ i t, t ∈ Icc a (a+b) → |r i t - u i t| ≤ ε i)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (responseGram a b r *ᵥ x) ≤
      (1+η) * (x ⬝ᵥ (responseGram a b u *ᵥ x)) +
        (1+η⁻¹) * b * (∑ i, ε i ^ 2) * (∑ i, x i ^ 2) := by
  rw [responseGram_sq a b r hr, responseGram_sq a b u hu]
  let R := fun t => ∑ i, x i * r i t
  let U := fun t => ∑ i, x i * u i t
  let E := (∑ i, ε i ^ 2) * (∑ i, x i ^ 2)
  have hR : Continuous R := continuous_finsetSum _ fun i _ => continuous_const.mul (hr i)
  have hU : Continuous U := continuous_finsetSum _ fun i _ => continuous_const.mul (hu i)
  have he' (t : ℝ) (ht : t ∈ Icc a (a+b)) : (R t - U t)^2 ≤ E := by
    have hd : R t - U t = ∑ i, x i * (r i t - u i t) := by
      simp only [R, U, mul_sub, Finset.sum_sub_distrib]
    have hh : (∑ i, (r i t - u i t)^2) ≤ ∑ i, ε i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i t ht) 2
    rw [hd]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => r i t - u i t)).trans
      (by
        unfold E
        rw [mul_comm (∑ i, ε i ^ 2)]
        exact mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hb' : a ≤ a+b := le_add_of_nonneg_right hb
  have hmul : 0 ≤ 1+η⁻¹ := by positivity
  have hI₁ : IntegrableOn (fun t => R t ^ 2) (Icc a (a+b)) :=
    (hR.pow 2).integrableOn_Icc
  have hI₂ : IntegrableOn (fun t => U t ^ 2) (Icc a (a+b)) :=
    (hU.pow 2).integrableOn_Icc
  have hI₃ : IntegrableOn (fun _ : ℝ => (1+η⁻¹) * E) (Icc a (a+b)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h : (∫ t in Icc a (a+b), R t ^ 2) ≤
      ∫ t in Icc a (a+b), (1+η) * U t ^ 2 + (1+η⁻¹) * E := by
    apply setIntegral_mono_on hI₁ ((hI₂.const_mul _).add hI₃) measurableSet_Icc
    intro t ht
    change R t ^ 2 ≤ (1+η) * U t ^ 2 + (1+η⁻¹) * E
    have hcross : 0 ≤ η * U t ^ 2 - 2 * U t * (R t - U t) +
        η⁻¹ * (R t - U t)^2 := by
      apply nonneg_of_mul_nonneg_left _ hη
      rw [add_mul, sub_mul, show (η⁻¹ * (R t - U t)^2) * η = (R t - U t)^2 by
        rw [mul_comm η⁻¹ _, mul_assoc, inv_mul_cancel₀ hη.ne', mul_one]]
      nlinarith only [sq_nonneg (η * U t - (R t - U t))]
    linarith only [hcross,
      mul_le_mul_of_nonneg_left (he' t ht) hmul,
      show R t ^ 2 = U t ^ 2 + 2 * U t * (R t - U t) + (R t - U t)^2 by ring]
  erw [integral_add (hI₂.const_mul _) hI₃, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le hb', smul_eq_mul, add_sub_cancel_left] at h
  unfold E at h
  change (∫ t in Icc a (a+b), R t ^ 2) ≤ _
  linarith only [h, show
    b * ((1+η⁻¹) * ((∑ i, ε i ^ 2) * (∑ i, x i ^ 2))) =
      (1+η⁻¹) * b * (∑ i, ε i ^ 2) * (∑ i, x i ^ 2) by ring]

theorem mass_response {a b : ℝ} {K : Band} (hk : K ∈ strip a b)
    {r : ℝ → ℝ} (hr : Continuous r) :
    (∫ t, row K t * r t)^2 ≤ mass K * (∫ t in Icc a (a+b), (r t)^2) := by
  have hK := (smooth K).continuous
  have h₁ := (hK.mul hK).integrableOn_Icc (a := a) (b := a+b) (μ := volume)
  have h₂ := (hK.mul hr).integrableOn_Icc (a := a) (b := a+b) (μ := volume)
  have h₃ := (hr.pow 2).integrableOn_Icc (a := a) (b := a+b) (μ := volume)
  have restrict (f : ℝ → ℝ) : (∫ t in Icc a (a+b), row K t * f t) = ∫ t, row K t * f t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hk t ht, zero_mul]
  have h (s : ℝ) : 0 ≤ mass K * (s*s) + 2 * (∫ t, row K t * r t) * s +
      ∫ t in Icc a (a+b), (r t)^2 := by
    have hi : 0 ≤ ∫ t in Icc a (a+b),
        (s*s) * (row K t * row K t) + (2*s) * (row K t * r t) + (r t)^2 := by
      apply setIntegral_nonneg measurableSet_Icc
      intro t _
      nlinarith only [sq_nonneg (s * row K t + r t)]
    erw [integral_add ((h₁.const_mul _).add (h₂.const_mul _)) h₃,
      integral_add (h₁.const_mul _) (h₂.const_mul _),
      integral_const_mul, integral_const_mul, restrict _, restrict _] at hi
    simp only [mass, auto_apply, sub_zero]
    simp only [Pi.pow_apply] at hi
    linarith only [hi]
  have ht := discrim_le_zero h
  unfold discrim at ht
  linarith only [ht]

namespace Cut

set_option maxHeartbeats 2000000 in
theorem mixed_joint {b : ℝ} (c : Cut b) (a : ℝ) {n : ℕ}
    (L : Fin n → Band) (g : Fin n → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (rep : ∀ i, ∀ K ∈ high a b c.size, interaction K (L i) = ∫ t, row K t * g i t)
    (p : Fin n → ℝ[X]) (hp : ∀ i, (p i).natDegree < c.size)
    (x : Fin n → ℝ) {K : Band} (hk : K ∈ high a b c.size) :
    interaction K (combination L x)^2 ≤ mass K *
      (x ⬝ᵥ (responseGram a b (fun i t => g i t - (p i).eval t) *ᵥ x)) := by
  let r := fun i t => g i t - (p i).eval t
  have hr (i) : Continuous (r i) := (hg i).sub (p i).continuous
  have hzero (i) : (∫ t, row K t * (p i).eval t) = 0 := by
    have h := eval_moments ((LinearMap.mem_ker.mp hk.2).trans
      (map_zero (momentsMap c.size)).symm) (p i) (hp i)
    simpa only [map_zero, Pi.zero_apply, zero_mul, integral_zero] using h
  have hint (i) (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun t => x i * (row K t * f t)) :=
    (((smooth K).continuous.mul hf).integrable_of_hasCompactSupport (compact K).mul_right).const_mul _
  have hrep : interaction K (combination L x) = ∫ t, row K t * ∑ i, x i * r i t := by
    rw [swap_J, expand_J]
    simp_rw [fun i => swap_J (L i) K, rep _ K hk, Finset.mul_sum,
      show ∀ t i, row K t * (x i * r i t) = x i * (row K t * r i t)
        from fun _ _ => by ring]
    rw [integral_finsetSum _ (fun i _ => hint i (r i) (hr i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    simp_rw [r, mul_sub]
    have hg' : Integrable (fun t => row K t * g i t) :=
      ((smooth K).continuous.mul (hg i)).integrable_of_hasCompactSupport (compact K).mul_right
    have hp' : Integrable (fun t => row K t * (p i).eval t) :=
      ((smooth K).continuous.mul (p i).continuous).integrable_of_hasCompactSupport
        (compact K).mul_right
    rw [integral_sub hg' hp', hzero, sub_zero]
  let R := fun t => ∑ i, x i * r i t
  have hR : Continuous R := continuous_finsetSum _ fun i _ => continuous_const.mul (hr i)
  have hmass : (∫ t, row K t * R t)^2 ≤ mass K * (∫ t in Icc a (a+b), (R t)^2) :=
    mass_response hk.1 hR
  have hgram : (∫ t in Icc a (a+b), (R t)^2) = x ⬝ᵥ (responseGram a b r *ᵥ x) :=
    (responseGram_sq a b r hr x).symm
  exact (congrArg (fun t : ℝ => t^2) hrep).le.trans
    (hmass.trans (congrArg (mass K * ·) hgram).le)

set_option maxHeartbeats 2000000 in
/-- A joint response enclosure yields a lower certificate on the selected fibre. -/
theorem joint_lower {b : ℝ} (c : Cut b) (a : ℝ) {n : ℕ}
    (L : Fin n → Band)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (rep : ∀ i, ∀ K ∈ high a b c.size, interaction K (L i) = ∫ t, row K t * g i t)
    (p : Fin n → ℝ[X]) (hp : ∀ i, (p i).natDegree < c.size) (x : Fin n → ℝ)
    (F : ↥(strip a b)) (hF : F.val = combination L x) :
    defect F.val - x ⬝ᵥ (responseGram a b (fun i t => g i t - (p i).eval t) *ᵥ x) ≤
      c.minimumValue a F := by
  let r := fun i t => g i t - (p i).eval t
  let allowance := x ⬝ᵥ (responseGram a b r *ᵥ x)
  have hr (i) : Continuous (r i) := (hg i).sub (p i).continuous
  have hn : 0 ≤ allowance := by
    change 0 ≤ x ⬝ᵥ (responseGram a b r *ᵥ x)
    rw [responseGram_sq a b r hr]
    exact setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have bound (K : Band) (hk : K ∈ high a b c.size) :
      interaction K F.val ^ 2 ≤ defect K * allowance := by
    rw [hF]
    have h : interaction K (combination L x)^2 ≤ mass K * allowance :=
      c.mixed_joint a L g hg rep p hp x hk
    exact h.trans (mul_le_mul_of_nonneg_right (c.kernel_gap a hk) hn)
  exact (c.residual_iff a F hn).mpr bound

end Cut
end
end WeilF1.Geometry.Plane
