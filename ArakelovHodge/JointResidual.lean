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
