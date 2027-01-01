import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Semiring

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

/-- Conservative endpoint arithmetic gives a pointwise lower bound
on the whole interval, including discontinuities in the edge cost. -/
theorem mesh_lower {N : ℕ} (hN : 0 < N) {r v e : ℝ → ℝ} {c : ℝ}
    (hr : AntitoneOn r (Icc 0 1)) (hv : MonotoneOn v (Icc 0 1))
    (he : MonotoneOn e (Icc 0 1))
    (hmesh : ∀ j : Fin N,
      c ≤ r (((j : ℝ)+1)/N) + v ((j : ℝ)/N) - e (((j : ℝ)+1)/N))
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    c ≤ r z + v z - e z := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hcell : ∃ j : Fin N, ((j : ℝ)/N ≤ z) ∧ z ≤ ((j : ℝ)+1)/N := by
    rcases lt_or_eq_of_le hz.2 with hlt | heq
    · let j := Nat.floor ((N : ℝ)*z)
      have hpos : 0 ≤ (N : ℝ)*z := mul_nonneg hn.le hz.1
      have hj : j < N := (Nat.floor_lt hpos).mpr (by nlinarith only [mul_lt_mul_of_pos_left hlt hn])
      refine ⟨⟨j, hj⟩, (div_le_iff₀ hn).mpr ?_, (le_div_iff₀ hn).mpr ?_⟩
      · simpa only [Fin.val_mk, mul_comm z] using Nat.floor_le hpos
      · simpa only [Fin.val_mk, mul_comm z] using (Nat.lt_floor_add_one ((N : ℝ)*z)).le
    · have hj : N-1 < N := by omega
      have hk : (((N-1 : ℕ) : ℝ)+1) = (N : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
      refine ⟨⟨N-1, hj⟩, (div_le_iff₀ hn).mpr ?_, (le_div_iff₀ hn).mpr ?_⟩
      · change ((N-1 : ℕ) : ℝ) ≤ z * N
        rw [heq, one_mul]
        exact_mod_cast Nat.sub_le N 1
      · change z * N ≤ ((N-1 : ℕ) : ℝ)+1
        rw [heq, one_mul, hk]
  obtain ⟨j, hlo, hhi⟩ := hcell
  have hu : ((j : ℝ)+1)/N ≤ 1 := by
    apply (div_le_iff₀ hn).mpr
    have hk : j.val+1 ≤ N := j.isLt
    rw [one_mul]
    exact_mod_cast hk
  have h₀ : (j : ℝ)/N ∈ Icc 0 1 :=
    ⟨by positivity, hlo.trans hz.2⟩
  have h₁ : ((j : ℝ)+1)/N ∈ Icc 0 1 := ⟨hz.1.trans hhi, hu⟩
  linarith only [hmesh j, hr hz h₁ hhi, hv h₀ hz hlo, he hz h₁ hhi]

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

private def rowAntiderivative : List ℚ := [0, 9917826435/2147483648, 0, -1101980715/134217728, 0, 5950695861/268435456, 0, -49589132175/939524096, 0, 167133741775/1610612736, 0, -246142419705/1476395008, 0, 763672635495/3489660928, 0, -31516648449/134217728, 0, 3754189006425/18253611008, 0, -373223468475/2550136832, 0, 157583242245/1879048192, 0, -117720287685/3087007744, 0, 180504441117/13421772800, 0, -12856441675/3623878656, 0, 5129910225/7784628224, 0, -319929885/4160749568, 0, 100180065/23622320128]

private def polyEvalQ (c : List ℚ) (w : ℚ) : ℚ :=
  ∑ j ∈ Finset.range c.length, c[j]! * w ^ j

/-- The row term at a rational normalized coordinate. -/
def highRowQ (z : ℚ) : ℚ :=
  (polyEvalQ rowAntiderivative ((1+z)/2) + polyEvalQ rowAntiderivative ((1-z)/2))/2

def potentialQ (z : ℚ) : ℚ :=
  -13655/10000 + ∑ j ∈ Finset.range 12, z^(2*(j+1))/(2*(j+1))

def edgeCostQ (z : ℚ) : ℚ := (if 49/50 < z then 491/1000 else 0) + (3/10)*(7/10)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem high_mesh_q : ∀ j : Fin 100,
    (643/5000 : ℚ) ≤ highRowQ ((((j : ℕ) : ℚ)+1)/100) + potentialQ (((j : ℕ) : ℚ)/100) -
      edgeCostQ ((((j : ℕ) : ℚ)+1)/100) := by decide +kernel

/-- Physical width and centred coordinate for the comparison at the origin. -/
def width : ℝ := 7/10
def coord (t : ℝ) : ℝ := 2*t/width-1
def potential (z : ℝ) : ℝ :=
  -13655/10000 + ∑ j ∈ Finset.range 12, z^(2*(j+1))/(2*(j+1))
def edge (z : ℝ) : ℝ := if 49/50 < z then 491/1000 else 0
def weight (t : ℝ) : ℝ := potential |coord t| - edge |coord t|

theorem width_pos : 0 < width := by norm_num [width]

theorem coord_mem {t : ℝ} (ht : t ∈ Icc 0 width) : |coord t| ∈ Icc 0 1 := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  unfold coord width
  unfold width at ht
  constructor <;> linarith [ht.1, ht.2]

private def prim (x : ℝ) := polyEval rowAntiderivative x
private def halfRow (z : ℝ) := (prim ((1+z)/2) + prim ((1-z)/2))/2

set_option maxHeartbeats 6000000 in
private theorem prim_deriv (x : ℝ) : HasDerivAt prim (inverseMinorant x) x := by
  have h : HasDerivAt prim
      (∑ j ∈ Finset.range rowAntiderivative.length,
        (rowAntiderivative[j]! : ℝ) * (j * x ^ (j-1))) x := by
    unfold prim polyEval
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j x).const_mul _
  have he : inverseMinorant x =
      ∑ j ∈ Finset.range rowAntiderivative.length,
        (rowAntiderivative[j]! : ℝ) * (j * x ^ (j-1)) := by
    norm_num [inverseMinorant, binomialCoefficients, polyEval, rowAntiderivative,
      Finset.sum_range_succ]
    ring
  rw [he]
  exact h

private theorem minor_anti : AntitoneOn inverseMinorant (Icc 0 1) := by
  intro x hx y hy h
  have hc : ∀ j : Fin binomialCoefficients.length, 0 ≤ binomialCoefficients[j.val]! := by
    decide +kernel
  unfold inverseMinorant polyEval
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hc ⟨j, Finset.mem_range.mp hj⟩)
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2))
    (sub_le_sub_left (pow_le_pow_left₀ hx.1 h 2) _) _

set_option maxHeartbeats 3000000 in
private theorem halfRow_anti : AntitoneOn halfRow (Icc 0 1) := by
  let d := fun z : ℝ => (inverseMinorant ((1+z)/2) / 2 - inverseMinorant ((1-z)/2) / 2)/2
  have hd (z : ℝ) : HasDerivAt halfRow (d z) z := by
    have hl := (prim_deriv ((1+z)/2)).comp z
      (((hasDerivAt_const z (1:ℝ)).add (hasDerivAt_id z)).div_const 2)
    have hr := (prim_deriv ((1-z)/2)).comp z
      (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).div_const 2)
    convert (hl.add hr).div_const 2 using 1 <;> first | rfl | unfold d; ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
  intro z hz
  obtain ⟨hl,hu⟩ := interior_subset hz
  rw [(hd z).deriv]
  unfold d
  have h := minor_anti (show (1-z)/2 ∈ Icc 0 1 from ⟨by linarith, by linarith⟩)
    (show (1+z)/2 ∈ Icc 0 1 from ⟨by linarith, by linarith⟩) (by linarith)
  linarith

private theorem halfRow_cast (z : ℚ) : (highRowQ z : ℝ) = halfRow z := by
  simp [highRowQ, halfRow, prim, polyEvalQ, polyEval, Rat.cast_sum]

private theorem potential_cast (z : ℚ) : (potentialQ z : ℝ) = potential z := by
  simp [potentialQ, potential, Rat.cast_sum]

private theorem edge_cast (z : ℚ) :
    (edgeCostQ z : ℝ) = edge z + 3/10*width := by
  have h : (49/50 : ℚ) < z ↔ (49/50 : ℝ) < (z : ℝ) := by
    have hh : ((49/50 : ℚ) : ℝ) < (z : ℝ) ↔ (49/50 : ℚ) < z := Rat.cast_lt
    push_cast at hh
    exact hh.symm
  by_cases ht : (49/50 : ℚ) < z
  · simp [edgeCostQ, edge, width, ht, h.mp ht]
  · simp [edgeCostQ, edge, width, ht, mt h.mpr ht]

/-- Transfer the exact rational mesh to every real coordinate. -/
private theorem real_mesh {z : ℝ} (hz : z ∈ Icc 0 1) :
    (643/5000 : ℝ) ≤ halfRow z + potential z - (edge z + 3/10*width) := by
  refine mesh_lower (N := 100) (by decide) halfRow_anti (v := potential)
    (e := fun u => edge u + 3/10*width) ?_ ?_ ?_ hz
  · intro x hx y _ h
    unfold potential
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 h _) (by positivity)
  · intro x _ y _ h
    refine add_le_add ?_ le_rfl
    unfold edge
    split_ifs <;> linarith
  · intro j
    have h := (Rat.cast_le (K := ℝ)).mpr (high_mesh_q j)
    rw [Rat.cast_sub, Rat.cast_add, halfRow_cast, potential_cast, edge_cast] at h
    push_cast at h ⊢
    exact h

private def minorPoly : ℝ[X] :=
  C width⁻¹ * ∑ j ∈ Finset.range binomialCoefficients.length,
    C (binomialCoefficients[j]! : ℝ) * (1 - (X * C width⁻¹)^2)^j

private theorem minor_eval (x : ℝ) :
    minorPoly.eval x = inverseMinorant (x/width) / width := by
  simp only [minorPoly, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub,
    eval_one, eval_X, inverseMinorant, polyEval, div_eq_mul_inv]
  rw [mul_comm]

private theorem minor_degree : minorPoly.natDegree < 33 := by
  have hb : (1 - (X * C width⁻¹)^2 : ℝ[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    rw [natDegree_pow]
    have h : (X * C width⁻¹ : ℝ[X]).natDegree ≤ (X : ℝ[X]).natDegree + (C width⁻¹).natDegree := natDegree_mul_le
    simp only [natDegree_X, natDegree_C] at h
    omega
  apply Nat.lt_succ_of_le
  unfold minorPoly
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' : j < 17 := Finset.mem_range.mp hj
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add, natDegree_pow]
  exact Nat.mul_le_mul (show j ≤ 16 by omega) hb

private theorem minor_even (x : ℝ) : minorPoly.eval (-x) = minorPoly.eval x := by
  rw [minor_eval, minor_eval, neg_div, inverseMinorant, inverseMinorant, neg_sq]

private theorem minor_lower (x : ℝ) (hx : 0 < |x|) (hb : |x| ≤ width-0) :
    minorPoly.eval x ≤ 1/|x| := by
  rw [sub_zero] at hb
  have hw := width_pos
  rw [minor_eval, show inverseMinorant (x/width) = inverseMinorant (|x|/width) by
    simp only [inverseMinorant, div_pow, sq_abs]]
  refine (div_le_div_of_nonneg_right (inverseMinorant_bound (div_pos hx hw)
    ((div_le_one hw).mpr hb)) hw.le).trans_eq ?_
  field_simp

private theorem minor_row (t : ℝ) :
    (∫ s in Icc 0 width, minorPoly.eval (t-s)) = 2 * halfRow |coord t| := by
  have hd (s : ℝ) : HasDerivAt (fun u => prim ((u-t)/width))
      (minorPoly.eval (t-s)) s := by
    rw [show t-s = -(s-t) by ring, minor_even, minor_eval]
    convert (prim_deriv ((s-t)/width)).comp s
      (((hasDerivAt_id s).sub_const t).div_const width) using 1 <;> first | rfl | ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((minorPoly.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  have ho (x : ℝ) : prim (-x) = -prim x := by
    norm_num [prim, rowAntiderivative, polyEval, Finset.sum_range_succ]
    <;> ring
  rw [show (0-t)/width = -(t/width) by ring, ho,
    show t/width = (1+coord t)/2 by unfold coord; ring,
    show (width-t)/width = (1-coord t)/2 by
      unfold coord width
      ring]
  unfold halfRow
  rcases le_total 0 (coord t) with h | h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add]; ring

private theorem row_floor {t : ℝ} (ht : t ∈ Icc 0 width) :
    (643/5000 : ℝ) + 3/10*width ≤
      (∫ s in Icc 0 width, minorPoly.eval (t-s))/2 + weight t := by
  rw [minor_row, weight]
  linarith only [real_mesh (coord_mem ht)]

def mass (f : ℝ → ℝ) := ∫ t in Icc 0 width, f t ^ 2
def energy (f : ℝ → ℝ) :=
  (∫ t in Icc 0 width, ∫ s in Icc 0 width, (f t-f s)^2 / |t-s|)/4
def weighted (f : ℝ → ℝ) := ∫ t in Icc 0 width, f t ^ 2 * weight t

theorem weight_int : IntegrableOn weight (Icc 0 width) := by
  have hp : Continuous (fun t => potential |coord t|) := by
    have hz : Continuous (fun t => |coord t|) := by unfold coord; fun_prop
    exact (continuous_const (y := (-13655/10000:ℝ))).add
      (continuous_finsetSum (f := fun (j : ℕ) (t : ℝ) =>
        |coord t|^(2*(j+1))/(2*((j:ℝ)+1))) (Finset.range 12)
        (fun j _ => (hz.pow (2*(j+1))).div_const _))
  have he : IntegrableOn (fun t => edge |coord t|) (Icc 0 width) := by
    have hm : MeasurableSet {t : ℝ | 49/50 < |coord t|} :=
      measurableSet_lt measurable_const (by unfold coord; fun_prop)
    exact (integrableOn_const (C := (491/1000 : ℝ)) isCompact_Icc.measure_ne_top).indicator hm
  exact hp.integrableOn_Icc.sub he

theorem weighted_int {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun t => f t^2 * weight t) (Icc 0 width) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := width)).exists_bound_of_continuousOn (hf.pow 2).continuousOn
  exact Integrable.bdd_mul weight_int (hf.pow 2).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
        exact hM t ht : ∀ᵐ t ∂volume.restrict (Icc 0 width), ‖f t^2‖ ≤ M)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem local_gap {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hL : ∀ t ∈ Icc 0 width, ∀ s ∈ Icc 0 width, |f t-f s| ≤ L*|t-s|)
    (hm : ∀ k < 33, (∫ t in Icc 0 width, f t * t ^ k) = 0) :
    (643/5000 + 3/10*width) * mass f ≤ energy f + weighted f := by
  let r := fun t => ∫ s in Icc 0 width, minorPoly.eval (t-s)
  have hr : Continuous r := by
    rw [show r = fun t => 2 * halfRow |coord t| from funext minor_row]
    have hc : Continuous prim := continuous_iff_continuousAt.mpr fun x =>
      (prim_deriv x).continuousAt
    have hz : Continuous (fun t => |coord t|) := by unfold coord; fun_prop
    have one : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
    exact (((hc.comp ((one.add hz).div_const 2)).add
      (hc.comp ((one.sub hz).div_const 2))).div_const 2).const_mul 2
  have h₁ : IntegrableOn (fun t => f t ^ 2 * r t) (Icc 0 width) :=
    ((hf.pow 2).mul hr).integrableOn_Icc
  have h₂ := weighted_int hf
  have h : (∫ t in Icc 0 width, (643/5000 + 3/10*width) * f t^2) ≤
      ∫ t in Icc 0 width, (f t^2 * r t) / 2 + f t^2 * weight t := by
    apply setIntegral_mono_on ((hf.pow 2).integrableOn_Icc.const_mul _)
      ((h₁.div_const _).add h₂) measurableSet_Icc
    intro t ht
    have hrow : 643/5000 + 3/10*width ≤ r t / 2 + weight t := row_floor ht
    change (643/5000 + 3/10*width) * f t^2 ≤ (f t^2 * r t)/2 + f t^2 * weight t
    linarith only [mul_le_mul_of_nonneg_left hrow (sq_nonneg (f t))]
  rw [integral_const_mul, integral_add (h₁.div_const _) h₂, integral_div] at h
  have he := energy_ge_polynomial_row width_pos.le hf hL hm minorPoly
    minor_degree minor_even minor_lower
  unfold mass energy weighted
  dsimp only [r] at h
  linarith only [he,h]

end

end WeilF1.LogarithmicMoments
