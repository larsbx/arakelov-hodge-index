import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Polynomial minorants of logarithmic energy on a moment kernel

The mass term after applying a polynomial minorant can be controlled
pointwise. The convolution term vanishes when the ordinary moments
through the degree of the minorant vanish.
-/

open MeasureTheory Set Polynomial

namespace WeilF1.LogarithmicMoments

noncomputable section

private theorem integral_eval_vanish {a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) (hm : ∀ k < n, (∫ t in Icc a b, f t * t ^ k) = 0)
    (p : ℝ[X]) (hp : p.natDegree < n) :
    (∫ t in Icc a b, f t * p.eval t) = 0 := by
  simp_rw [eval_eq_sum_range' hp, Finset.mul_sum,
    show ∀ (t : ℝ) (j : ℕ), f t * (p.coeff j * t ^ j) =
      p.coeff j * (f t * t ^ j) from fun _ _ => by ring]
  have hi (j : ℕ) : IntegrableOn (fun t => p.coeff j * (f t * t ^ j)) (Icc a b) :=
    ((hf.mul (continuous_id.pow j)).integrableOn_Icc (μ := volume)).const_mul _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul]
  exact Finset.sum_eq_zero fun j hj => by rw [hm j (Finset.mem_range.mp hj), mul_zero]

theorem polynomial_row_vanish {a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) (hm : ∀ k < n, (∫ t in Icc a b, f t * t ^ k) = 0)
    (p : ℝ[X]) (hp : p.natDegree < n) (t : ℝ) :
    (∫ s in Icc a b, f s * p.eval (t-s)) = 0 := by
  let q := p.comp (C t - X)
  have hdeg : (C t - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hq : q.natDegree < n := lt_of_le_of_lt
    (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree hdeg)) hp
  simpa [q, eval_comp] using integral_eval_vanish hf hm q hq

/-- The energy of an even polynomial kernel is a mass integral on
the high moment space. -/
theorem polynomial_energy_high {a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) (hm : ∀ k < n, (∫ t in Icc a b, f t * t ^ k) = 0)
    (p : ℝ[X]) (hp : p.natDegree < n) (he : ∀ x, p.eval (-x) = p.eval x) :
    (∫ t in Icc a b, ∫ s in Icc a b, p.eval (t-s) * (f t - f s)^2) =
      2 * ∫ t in Icc a b, f t^2 * (∫ s in Icc a b, p.eval (t-s)) := by
  let I := Icc a b
  let μ := (volume : Measure ℝ).restrict I
  let L := fun z : ℝ × ℝ => f z.1^2 * p.eval (z.1-z.2)
  let R := fun z : ℝ × ℝ => f z.2^2 * p.eval (z.2-z.1)
  let C := fun z : ℝ × ℝ => (2 * f z.1) * (f z.2 * p.eval (z.1-z.2))
  have compactInt (g : ℝ × ℝ → ℝ) (hg : Continuous g) : Integrable g (μ.prod μ) := by
    change Integrable g (((volume : Measure ℝ).restrict I).prod (volume.restrict I))
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (fun z : ℝ × ℝ => p.eval (z.1-z.2)) :=
    p.continuous.comp (continuous_fst.sub continuous_snd)
  have hL : Integrable L (μ.prod μ) := compactInt L (((hf.comp continuous_fst).pow 2).mul hc)
  have hR : Integrable R (μ.prod μ) := compactInt R (((hf.comp continuous_snd).pow 2).mul
    (p.continuous.comp (continuous_snd.sub continuous_fst)))
  have hC : Integrable C (μ.prod μ) := compactInt C
    (((hf.comp continuous_fst).const_mul 2).mul ((hf.comp continuous_snd).mul hc))
  have hsym : (∫ z, R z ∂μ.prod μ) = ∫ z, L z ∂μ.prod μ :=
    integral_prod_swap L
  have hcross : (∫ z, C z ∂μ.prod μ) = 0 := by
    rw [integral_prod _ hC]
    simp only [C, integral_const_mul]
    simp_rw [show ∀ t : ℝ, (∫ s, (f s * p.eval (t-s)) ∂μ) = 0
      from polynomial_row_vanish hf hm p hp, mul_zero, integral_zero]
  change (∫ t, ∫ s, p.eval (t-s) * (f t - f s)^2 ∂μ ∂μ) =
    2 * ∫ t, f t^2 * (∫ s, p.eval (t-s) ∂μ) ∂μ
  have hexpand (t s : ℝ) :
      p.eval (t-s) * (f t - f s)^2 = (L (t,s) + R (t,s) - C (t,s)) := by
    simp only [L, R, C, show s-t = -(t-s) by ring, he]
    ring
  simp_rw [hexpand]
  change (∫ t, ∫ s, (L + R - C) (t,s) ∂μ ∂μ) = _
  rw [← integral_prod _ ((hL.add hR).sub hC)]
  have hLR : Integrable (fun z => L z + R z) (μ.prod μ) := hL.add hR
  change (∫ z, (L z + R z) - C z ∂μ.prod μ) = _
  rw [integral_sub hLR hC, integral_add hL hR, hsym, hcross, sub_zero,
    ← two_mul, integral_prod _ hL]
  simp only [L, integral_const_mul, Function.uncurry]

/-- A pointwise polynomial minorant gives a lower bound for the
singular energy on the high moment space. -/
theorem energy_ge_polynomial_row {a b L : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |f t-f s| ≤ L*|t-s|)
    (hm : ∀ k < n, (∫ t in Icc a b, f t * t ^ k) = 0)
    (p : ℝ[X]) (hp : p.natDegree < n) (he : ∀ x, p.eval (-x) = p.eval x)
    (hlower : ∀ x, 0 < |x| → |x| ≤ b-a → p.eval x ≤ 1/|x|) :
    2 * ∫ t in Icc a b, f t^2 * (∫ s in Icc a b, p.eval (t-s)) ≤
      ∫ t in Icc a b, ∫ s in Icc a b, (f t - f s)^2 / |t-s| := by
  let I := Icc a b
  let μ := (volume : Measure ℝ).restrict I
  let U := fun z : ℝ × ℝ => (f z.1 - f z.2)^2 / |z.1-z.2|
  let P := fun z : ℝ × ℝ => p.eval (z.1-z.2) * (f z.1-f z.2)^2
  have hdist {z : ℝ × ℝ} (hz : z ∈ I ×ˢ I) : |z.1-z.2| ≤ b-a := by
    rcases hz with ⟨ht, hs⟩
    exact abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hbound (z : ℝ × ℝ) (hz : z ∈ I ×ˢ I) : U z ≤ L^2*(b-a) := by
    by_cases h : z.1 = z.2
    · simp only [U, h, sub_self, zero_pow, Nat.ofNat_pos, abs_zero, div_zero]
      positivity
    · have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hL _ hz.1 _ hz.2) 2
      rw [sq_abs, mul_pow] at hh
      have hU : U z ≤ L^2*|z.1-z.2| := by
        apply (div_le_iff₀ hpos).mpr
        linarith only [hh, show L^2 * |z.1-z.2| * |z.1-z.2| = L^2 * |z.1-z.2|^2 by ring]
      exact hU.trans (mul_le_mul_of_nonneg_left (hdist hz) (sq_nonneg _))
  have hc : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hP : IntegrableOn P (I ×ˢ I) (volume.prod volume) := by
    exact ((p.continuous.comp (continuous_fst.sub continuous_snd)).mul
      (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2)).continuousOn.integrableOn_compact hc
  have hU : IntegrableOn U (I ×ˢ I) (volume.prod volume) := by
    have hmU : Measurable U := by unfold U; fun_prop
    apply Integrable.mono' (integrableOn_const (C := L^2*(b-a)) hc.measure_ne_top)
      hmU.aestronglyMeasurable
    apply (ae_restrict_iff' hc.measurableSet).mpr
    exact Filter.Eventually.of_forall fun z hz => by
      have hnonneg : 0 ≤ U z := div_nonneg (sq_nonneg _) (abs_nonneg _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound z hz
  have H : (∫ z in I ×ˢ I, P z ∂volume.prod volume) ≤
      ∫ z in I ×ˢ I, U z ∂volume.prod volume := by
    apply setIntegral_mono_on hP hU hc.measurableSet
    intro z hz
    by_cases h : z.1 = z.2
    · simp [P, U, h]
    · have hx := hlower _ (abs_pos.mpr (sub_ne_zero.mpr h)) (hdist hz)
      exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq (by
        dsimp only [U]
        ring)
  have heq : μ.prod μ = (volume.prod volume).restrict (I ×ˢ I) := Measure.prod_restrict _ _
  rw [← heq] at H
  have hp' : Integrable P (μ.prod μ) := heq ▸ hP
  have hu' : Integrable U (μ.prod μ) := heq ▸ hU
  rw [integral_prod _ hp', integral_prod _ hu'] at H
  rw [← polynomial_energy_high hf hm p hp he]
  exact H

private def binomialCoefficients : List ℚ := [1, 1/2, 3/8, 5/16, 35/128, 63/256, 231/1024, 429/2048, 6435/32768, 12155/65536, 46189/262144, 88179/524288, 676039/4194304, 1300075/8388608, 5014575/33554432, 9694845/67108864, 300540195/2147483648]

private def squareRemainder : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 583401555/2147483648, 1101980715/8589934592, 1565972595/17179869184, 9917826435/137438953472, 16529710725/274877906944, 56802096855/1099511627776, 99609474195/2199023255552, 1418249180205/35184372088832, 2552848524369/70368744177664, 9273167716725/281474976710656, 16966462415045/562949953421312, 124934859601695/4503599627370496, 231201291906585/9007199254740992, 859594546832175/36028797018963968, 1604312403073875/72057594037927936, 96151790024227575/4611686018427387904, 90324408810638025/4611686018427387904]

private def polyEval (c : List ℚ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range c.length, (c[j]! : ℝ) * w ^ j

/-- The finite binomial series gives a polynomial minorant for the
singularity at each positive normalized distance. -/
def inverseMinorant (s : ℝ) : ℝ :=
  polyEval binomialCoefficients (1-s^2)

private theorem nonneg_eval (c : List ℚ) (hc : ∀ j : Fin c.length, 0 ≤ c[j.val]!)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ polyEval c w := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by exact_mod_cast hc ⟨j, Finset.mem_range.mp hj⟩) (pow_nonneg hw _)

set_option maxHeartbeats 4000000 in
private theorem square_identity (w : ℝ) :
    1 - (1-w)*(polyEval binomialCoefficients w)^2 = polyEval squareRemainder w := by
  norm_num [polyEval, binomialCoefficients, squareRemainder, Finset.sum_range_succ]
  ring

theorem inverseMinorant_bound {s : ℝ} (hs : 0 < s) (h₁ : s ≤ 1) :
    inverseMinorant s ≤ 1/s := by
  have hw : 0 ≤ 1-s^2 := sub_nonneg.mpr (pow_le_one₀ hs.le h₁)
  have hR : 0 ≤ polyEval squareRemainder (1-s^2) :=
    nonneg_eval _ (by decide +kernel) hw
  rw [← square_identity] at hR
  have hC : 0 ≤ inverseMinorant s :=
    nonneg_eval _ (by decide +kernel) hw
  apply (le_div_iff₀ hs).mpr
  by_contra! h
  have ht : 0 < (inverseMinorant s*s-1)*(inverseMinorant s*s+1) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  change 0 ≤ 1 - (1 - (1-s^2)) * (inverseMinorant s)^2 at hR
  nlinarith only [hR, ht]

end

end WeilF1.LogarithmicMoments
