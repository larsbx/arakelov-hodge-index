import ArakelovHodge.ResidualBounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The mass lower bound in moment coordinates

The polynomial with coefficients obtained by solving the Gram system has
the prescribed moments. Its squared mass bounds the mass of every row in
the fibre. The short-strip estimate transfers this bound to the defect.
-/

open Matrix MeasureTheory Polynomial Set
namespace WeilF1.Geometry.Plane
noncomputable section

def momentGram (a b : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Icc a (a+b), t ^ i.val * t ^ j.val

theorem momentGram_entry {n : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (i j : Fin n) :
    momentGram a b n i j =
      ((a+b) ^ (i.val+j.val+1) - a ^ (i.val+j.val+1)) / (i.val+j.val+1) := by
  change (∫ t in Icc a (a+b), t ^ i.val * t ^ j.val) = _
  simp_rw [← pow_add]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hb),
    integral_pow, Nat.cast_add]

private def momentPolynomial {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∑ i, C (x i) * X ^ i.val

private theorem momentPolynomial_coeff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (momentPolynomial x).coeff i.val = x i := by
  classical
  simp [momentPolynomial, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff]

private theorem momentPolynomial_eval {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (momentPolynomial x).eval t = ∑ i, x i * t ^ i.val := by
  simp [momentPolynomial]

private theorem integral_polynomial_mul {n : ℕ} (a b : ℝ) (x : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in Icc a (a+b), (momentPolynomial x).eval t * f t) =
      x ⬝ᵥ (fun i => ∫ t in Icc a (a+b), t ^ i.val * f t) := by
  simp_rw [momentPolynomial_eval, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    (((continuous_id.pow i.val).mul hf).integrableOn_Icc).const_mul (x i))]
  simp [dotProduct, integral_const_mul]

private theorem momentGram_sq {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (momentGram a b n *ᵥ x) =
      ∫ t in Icc a (a+b), ((momentPolynomial x).eval t)^2 := by
  simp_rw [pow_two]
  rw [integral_polynomial_mul _ _ _ (momentPolynomial x).continuous]
  congr 1
  funext i
  simp_rw [mulVec, dotProduct, momentGram, of_apply, momentPolynomial_eval, Finset.mul_sum,
    show ∀ (t : ℝ) (j : Fin n), t ^ i.val * (x j * t ^ j.val) =
      x j * (t ^ i.val * t ^ j.val) from fun _ _ => by ring]
  rw [integral_finsetSum _ (fun j _ =>
    (((continuous_id.pow i.val).mul (continuous_id.pow j.val)).integrableOn_Icc).const_mul (x j))]
  simp [integral_const_mul, mul_comm]

theorem momentGram_posDef {n : ℕ} (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (momentGram a b n).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · apply Matrix.isHermitian_iff_isSymm.mpr
    exact Matrix.IsSymm.ext fun i j => by simp [momentGram, mul_comm]
  intro x hx
  rw [star_trivial, momentGram_sq]
  let p := momentPolynomial x
  have hp : p ≠ 0 := by
    intro h
    apply hx
    funext i
    rw [← momentPolynomial_coeff x i, show momentPolynomial x = 0 from h, coeff_zero, Pi.zero_apply]
  let S := Ioo a (a+b) ∩ Function.support (fun t => (p.eval t)^2)
  have hS : IsOpen S := isOpen_Ioo.inter (p.continuous.pow 2).isOpen_support
  have hne : S.Nonempty := by
    by_contra! he
    apply hp
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite (show a < a+b by linarith)).mono ?_
    intro t ht
    have hn : t ∉ S := by
      intro hm
      exact he ⟨t, hm⟩
    have hz : (p.eval t)^2 = 0 := Function.notMem_support.mp (fun hs => hn ⟨ht, hs⟩)
    exact (sq_eq_zero_iff.mp hz)
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun t => sq_nonneg (p.eval t)))
    (p.continuous.pow 2).integrableOn_Icc).2
      ((hS.measure_pos volume hne).trans_le (measure_mono fun t ht =>
        ⟨ht.2, Ioo_subset_Icc_self ht.1⟩))

private theorem probe_momentPolynomial {n : ℕ} {a b : ℝ} {F : Band}
    (hf : F ∈ strip a b) (x : Fin n → ℝ) :
    probe a b F (momentPolynomial x) =
      2 * (x ⬝ᵥ momentsMap n F) - x ⬝ᵥ (momentGram a b n *ᵥ x) := by
  have he : (∫ t, row F t * (momentPolynomial x).eval t) =
      x ⬝ᵥ momentsMap n F := by
    have h (g : ℝ → ℝ) : (∫ t in Icc a (a+b), row F t * g t) = ∫ t, row F t * g t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hf t ht, zero_mul]
    rw [← h]
    simp_rw [mul_comm (row F _)]
    rw [integral_polynomial_mul _ _ _ (smooth F).continuous]
    congr 1
    funext i
    change (∫ t in Icc a (a+b), t ^ i.val * row F t) = ∫ t, row F t * t ^ i.val
    simp_rw [mul_comm (_ ^ i.val) (row F _)]
    exact h _
  rw [probe, he, momentGram_sq]

/-- Inverse-Gram coercivity of the mass on an arbitrary positive-width strip. -/
theorem inverseGram_mass {n : ℕ} {a b : ℝ} (hb : 0 < b) {F : Band} (hf : F ∈ strip a b) :
    momentsMap n F ⬝ᵥ ((momentGram a b n)⁻¹ *ᵥ momentsMap n F) ≤ mass F := by
  let G := momentGram a b n
  let y := momentsMap n F
  let x := G⁻¹ *ᵥ y
  have hx : G *ᵥ x = y := by
    rw [show x = G⁻¹ *ᵥ y from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv G (Matrix.isUnit_iff_isUnit_det.mp (momentGram_posDef a hb).isUnit),
      one_mulVec]
  have h := probe_le hf (momentPolynomial x)
  rw [probe_momentPolynomial hf] at h
  change 2 * (x ⬝ᵥ y) - x ⬝ᵥ (G *ᵥ x) ≤ mass F at h
  rw [hx, two_mul, add_sub_cancel_right, dotProduct_comm] at h
  exact h

namespace Cut

/-- The same probe gives a corrected lower bound at every bounded width. -/
theorem inverseGram_corrected {b : ℝ} (c : Cut b) (a : ℝ) (F : ↥(strip a b)) :
    (c.read a F ⬝ᵥ ((momentGram a b c.size)⁻¹ *ᵥ c.read a F)) -
      polyPair c.poly F.val F.val ≤ c.minimumValue a F := by
  apply (c.fibre_infimum a ((c.read a).rangeRestrict F)).2
  rintro _ ⟨H, he, rfl⟩
  have hy : c.read a H = c.read a F := congrArg Subtype.val he
  have hQ := corrected_index c.pos c.below c.large H.property
  change momentsMap c.size H.val = momentsMap c.size F.val at hy
  have hM := inverseGram_mass (n := c.size) c.pos H.property
  rw [hy] at hM
  rw [polyPair_factors hy c.poly (Nat.lt_succ_self _)] at hQ
  change _ - _ ≤ defect H.val
  linarith only [hM, hQ]

/-- A lower bound on the fibre infimum in the original moment coordinates. -/
theorem inverseGram_lower {b : ℝ} (c : Cut b) (a : ℝ) (hb : b ≤ 1/64)
    (F : ↥(strip a b)) :
    (c.read a F ⬝ᵥ ((momentGram a b c.size)⁻¹ *ᵥ c.read a F)) / 8 ≤
      c.minimumValue a F := by
  apply (c.fibre_infimum a ((c.read a).rangeRestrict F)).2
  rintro _ ⟨H, he, rfl⟩
  have hy : c.read a H = c.read a F := congrArg Subtype.val he
  rw [← hy]
  exact (div_le_div_of_nonneg_right (inverseGram_mass c.pos H.property) (by norm_num)).trans
    (strip_gap hb H.property)

end Cut
end
end WeilF1.Geometry.Plane
