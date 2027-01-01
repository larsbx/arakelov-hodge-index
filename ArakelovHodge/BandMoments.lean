import ArakelovHodge.BandGluing

/-!
# The polynomial part of the mixed integral factors through ordinary moments
-/

open Real Set MeasureTheory Polynomial
open scoped Convolution
namespace WeilF1.Geometry.Plane
noncomputable section

def momentsMap (n : ℕ) : Band →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => moment (fun x => x ^ i.val) (by fun_prop)

theorem eval_moments {n : ℕ} {F G : Band} (h : momentsMap n F = momentsMap n G)
    (p : ℝ[X]) (hp : p.natDegree < n) :
    (∫ x, row F x * p.eval x) = ∫ x, row G x * p.eval x := by
  have he (A : Band) : (∫ x, row A x * p.eval x) =
      ∑ i ∈ Finset.range n, p.coeff i * ∫ x, row A x * x^i := by
    have hi (i : ℕ) : Integrable (fun x => p.coeff i * (row A x * x ^ i)) :=
      (((smooth A).continuous.mul (continuous_id.pow i)).integrable_of_hasCompactSupport
        (compact A).mul_right).const_mul _
    simp_rw [eval_eq_sum_range' hp, Finset.mul_sum,
      show ∀ (x : ℝ) (i : ℕ), row A x * (p.coeff i * x^i) =
        p.coeff i * (row A x * x^i) from fun _ _ => by ring]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_const_mul]
  rw [he, he]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact congrArg (p.coeff i * ·) (congrFun h ⟨i, Finset.mem_range.mp hi⟩)

def polyPair (p : ℝ[X]) (F G : Band) :=
  ∫ x, convolution F G x * p.eval x

private theorem fubini (F G : Band) (p : ℝ[X]) :
    Integrable (fun z : ℝ × ℝ => row F z.1 * row G (z.1-z.2) * p.eval z.2)
      (volume.prod volume) := by
  have hf := (smooth F).continuous
  have hg := (smooth G).continuous
  have hc : Continuous (fun z : ℝ × ℝ => row F z.1 * row G (z.1-z.2) * p.eval z.2) :=
    ((hf.comp continuous_fst).mul (hg.comp (continuous_fst.sub continuous_snd))).mul
      (p.continuous.comp continuous_snd)
  apply hc.integrable_of_hasCompactSupport
  obtain ⟨a, ha⟩ := exists_bound (compact F)
  obtain ⟨b, hb⟩ := exists_bound (compact G)
  refine HasCompactSupport.intro ((isCompact_Icc (a := -a) (b := a)).prod
    (isCompact_Icc (a := -(a+b)) (b := a+b))) ?_
  intro z hz
  by_cases h : a < |z.1|
  · simp [ha _ h]
  have hn : b < |z.1 - z.2| := by
    apply lt_of_not_ge
    intro ht
    have hu := abs_le.mp (le_of_not_gt h)
    exact hz ⟨hu, by constructor <;> linarith [hu.1, hu.2, (abs_le.mp ht).1, (abs_le.mp ht).2]⟩
  simp [hb _ hn]

theorem polyPair_eq (p : ℝ[X]) (F G : Band) :
    polyPair p F G = ∫ t, row F t * ∫ y, row G y * (p.comp (C t - X)).eval y := by
  have he : polyPair p F G =
      ∫ x, ∫ t, row F t * row G (t-x) * p.eval x := by
    unfold polyPair
    simp only [convolution, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      neg_sub, integral_mul_const]
  rw [he, ← integral_integral_swap (μ := volume) (ν := volume)
    (f := fun t x => row F t * row G (t-x) * p.eval x) (fubini F G p)]
  congr 1
  funext t
  rw [← integral_sub_left_eq_self (fun y => row G y * (p.comp (C t - X)).eval y)
    (μ := volume) t, ← integral_const_mul]
  simp only [eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel, mul_assoc]

theorem polyPair_right {n : ℕ} {F G : Band} (h : momentsMap n F = momentsMap n G)
    (p : ℝ[X]) (hp : p.natDegree < n) (A : Band) :
    polyPair p A F = polyPair p A G := by
  rw [polyPair_eq, polyPair_eq]
  congr 1
  funext t
  have hdeg : (C t - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hl : (p.comp (C t - X)).natDegree < n := lt_of_le_of_lt
    (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree hdeg)) hp
  rw [eval_moments h _ hl]

theorem polyPair_swap (p : ℝ[X]) (F G : Band) :
    polyPair p F G = polyPair (p.comp (-X)) G F := by
  unfold polyPair
  rw [← integral_sub_left_eq_self (fun x => convolution F G x * p.eval x)
    (μ := volume) 0, convolution, convolution, convolution_reflect (row F) (row G)]
  simp only [zero_sub, eval_comp, eval_neg, eval_X]

theorem polyPair_factors {n : ℕ} {F G : Band} (h : momentsMap n F = momentsMap n G)
    (p : ℝ[X]) (hp : p.natDegree < n) : polyPair p F F = polyPair p G G := by
  have hl : (p.comp (-X)).natDegree < n := lt_of_le_of_lt
    (natDegree_comp_le.trans (by simp)) hp
  rw [polyPair_right h p hp F, polyPair_swap p F G, polyPair_right h _ hl G,
    ← polyPair_swap]

theorem polyPair_vanish {n : ℕ} {F : Band} (h : momentsMap n F = 0)
    (p : ℝ[X]) (hp : p.natDegree < n) : polyPair p F F = 0 := by
  rw [polyPair_right (h.trans (map_zero (momentsMap n)).symm) p hp F, polyPair_eq]
  simp

end
end WeilF1.Geometry.Plane
