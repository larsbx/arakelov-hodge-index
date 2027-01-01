import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform enclosure for the regular first-return kernel

This proof applies Taylor estimates to separate exponential terms before
dividing by the distance, so the certification covers arbitrarily small
positive distances.
-/

open Real Finset
namespace WeilF1.FirstReturnKernel

noncomputable section

private def evaluate (c : List ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ range c.length, (c[j]! : ℝ) * x^j

def model (x : ℝ) : ℝ := evaluate [7/4, 1/48, 9/32, -7/11520, 1/512, 31/1935360, 23/61440, -127/309657600, -153/4587520, 73/7007109120, 16843/4954521600] x

private def oddPart (x : ℝ) : ℝ := evaluate [1, 0, 1/6, 0, 1/120, 0, 1/5040, 0, 1/362880, 0, 1/39916800, 0, 1/6227020800] x

private def evenPart (x : ℝ) : ℝ := evaluate [2, 0, 1/4, 0, 1/192, 0, 1/23040, 0, 1/5160960, 0, 1/1857945600, 0, 1/980995276800] x

private def positivePart (x : ℝ) : ℝ := evaluate [1/2, 1/8, 1/48, 1/384, 1/3840, 1/46080, 1/645120, 1/10321920, 1/185794560, 1/3715891200, 1/81749606400, 1/1961990553600, 1/51011754393600] x

private def derivativePart (x : ℝ) : ℝ := evaluate [0, 1/6, 0, 1/120, 0, 1/5040, 0, 1/362880, 0, 1/39916800, 0, 1/6227020800] x

private def residual (x : ℝ) : ℝ := evaluate [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1414477/2678117105664000, -900919/1307993702400, -60587/803435131699200, -40179571/892705701888000, -9967/4017175658496000, -902479/765176315904000, -121519/2892366474117120000, -6617159/385648863215616000, -24833/63632062430576640000, -461401/2892366474117120000, -73/21816707119054848000, -12349/11312366654324736000, 0, 1/3054338996667678720000] x

private def tay (x : ℝ) : ℝ := ∑ j ∈ range 14, x^j / (j.factorial : ℝ)

private theorem abs_evaluate_le (c : List ℚ) {x : ℝ} (hx : |x| ≤ 1) :
    |evaluate c x| ≤ ∑ j ∈ range c.length, |(c[j]! : ℝ)| := by
  unfold evaluate
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

private theorem abs_sub_le_add (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem taylor (x : ℝ) (hx : |x| ≤ 1) :
    |exp x - tay x| ≤ |x|^14 / 40000000000 := by
  have h := Real.exp_bound hx (n := 14) (by decide)
  unfold tay
  refine h.trans ?_
  norm_num [Nat.factorial] at *
  linarith only [pow_nonneg (abs_nonneg x) 14]

private theorem monomials {x : ℝ} :
    tay x - tay (-x) = 2*x*oddPart x ∧
    tay (x/2) + tay (-x/2) = evenPart x ∧
    tay (x/2) - 1 = x*positivePart x ∧
    oddPart x - 1 = x*derivativePart x ∧
    2*oddPart x*(evenPart x-model x)-positivePart x+derivativePart x = residual x := by
  norm_num [tay, oddPart, evenPart, model, positivePart, derivativePart, residual,
    evaluate, Finset.sum_range_succ, Nat.factorial] <;> (repeat' constructor) <;> ring

private theorem half_bounds {x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
    |x| ≤ 1 ∧ |-x| ≤ 1 ∧ |x/2| ≤ 1 ∧ |-x/2| ≤ 1 := by
  rw [abs_neg, abs_of_pos hx, abs_of_pos (half_pos hx),
    abs_of_neg (by linarith : -x/2 < 0)]
  exact ⟨h₁, h₁, by linarith, by linarith⟩

/-- Uniform error on the whole positive-distance interval for the
regular part of the ruling minus Archimedean kernel. -/
theorem model_error {x : ℝ} (hx : 0 < x) (hb : x ≤ 7/10) :
    |(2*cosh (x/2) - exp (x/2)/(exp x-exp (-x)) + 1/(2*x)) - model x| ≤
      1/1000000 := by
  let A := (exp x-exp (-x))/(2*x)
  let E := (exp (x/2)-1)/x
  let F := (A-1)/x
  let C := 2*cosh (x/2)
  let d : ℝ := 1/40000000000
  have hd : 0 ≤ d := by positivity
  have hx1 : x ≤ 1 := by linarith
  have hx' := (half_bounds hx hx1).1
  obtain ⟨ha, hc, he, hf, hres⟩ := monomials (x := x)
  have herr (u : ℝ) (hu : |u| ≤ x) : |exp u - tay u| ≤ x^14*d := by
    refine (taylor u (hu.trans hx1)).trans ?_
    simpa only [d, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu 14) hd
  have hp := herr x (by simp [abs_of_pos hx])
  have hn := herr (-x) (by simp [abs_of_pos hx])
  have hpos := herr (x/2) (by rw [abs_of_pos (half_pos hx)]; linarith)
  have hneg := herr (-x/2) (by rw [abs_of_neg (by linarith : -x/2 < 0)]; linarith)
  have hA : |A - oddPart x| ≤ x^13*d := by
    have ht : 2*x*(A-oddPart x) = (exp x-tay x)-(exp (-x)-tay (-x)) := by
      rw [show (exp x-tay x)-(exp (-x)-tay (-x)) = exp x-exp (-x)-(tay x-tay (-x)) by ring, ha]
      dsimp only [A]
      field_simp
    have h := (abs_sub_le_add _ _).trans (add_le_add hp hn)
    rw [← ht, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)*x)] at h
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)*x by positivity)
    convert h using 1 <;> ring
  have hE : |E - positivePart x| ≤ x^13*d := by
    have ht : x*(E-positivePart x) = exp (x/2)-tay (x/2) := by
      rw [sub_eq_iff_eq_add.mp he]
      dsimp only [E]
      field_simp <;> ring
    rw [← ht, abs_mul, abs_of_pos hx] at hpos
    apply le_of_mul_le_mul_left _ hx
    convert hpos using 1 <;> ring
  have hF : |F - derivativePart x| ≤ d := by
    have ht : x*(F-derivativePart x) = A-oddPart x := by
      dsimp only [F]
      rw [mul_sub, show x*((A-1)/x) = A-1 by field_simp, ← hf]
      ring
    rw [← ht, abs_mul, abs_of_pos hx] at hA
    have hh : x^13 ≤ x := by
      calc
        x^13 = x*x^12 := by ring
        _ ≤ x := mul_le_of_le_one_right hx.le (pow_le_one₀ hx.le hx1)
    exact le_of_mul_le_mul_left (hA.trans (mul_le_mul_of_nonneg_right hh hd)) hx
  have hCb : |C - evenPart x| ≤ 2*d := by
    have ht : C - evenPart x = (exp (x/2)-tay (x/2))+(exp (-x/2)-tay (-x/2)) := by
      rw [← hc, show C = exp (x/2)+exp (-x/2) from by
        simp only [C, cosh_eq, neg_div]
        ring]
      ring
    rw [ht]
    refine (abs_add_le _ _).trans ((add_le_add (herr (x/2) (by rw [abs_of_pos (half_pos hx)]; linarith)) hneg).trans ?_)
    have hu := mul_le_of_le_one_left hd (pow_le_one₀ (n := 14) hx.le hx1)
    linarith only [hu]
  have hAb : |A-oddPart x| ≤ d := hA.trans
    (mul_le_of_le_one_left hd (pow_le_one₀ hx.le hx1))
  have hEb : |E-positivePart x| ≤ d := hE.trans
    (mul_le_of_le_one_left hd (pow_le_one₀ hx.le hx1))
  have hres' : |residual x| ≤ 1/1000000 := by
    apply (abs_evaluate_le _ hx').trans
    norm_num [residual, Finset.sum_range_succ]
  have ho : |oddPart x| ≤ 3/2 := by
    apply (abs_evaluate_le _ hx').trans
    norm_num [oddPart, Finset.sum_range_succ]
  have hvc : |evenPart x| ≤ 5/2 := by
    exact (abs_evaluate_le _ hx').trans (by norm_num [Finset.sum_range_succ])
  have hvk : |model x| ≤ 5/2 := by
    exact (abs_evaluate_le _ hx').trans (by norm_num [Finset.sum_range_succ])
  have hv : |evenPart x-model x| ≤ 5 := by
    linarith only [abs_sub_le_add (evenPart x) (model x), hvc, hvk]
  have hAhi : |A| ≤ 2 := by
    have ht := (abs_add_le (A-oddPart x) (oddPart x)).trans (add_le_add hAb ho)
    dsimp only [d] at ht
    rw [sub_add_cancel] at ht
    linarith only [ht]
  have hAlo : 1 ≤ A := by
    have hm : Monotone fun t : ℝ => sinh t - t :=
      monotone_of_hasDerivAt_nonneg
        (fun t => (hasDerivAt_sinh t).sub (hasDerivAt_id t))
        (fun t => sub_nonneg.mpr (one_le_cosh t))
    have hv := hm hx.le
    simp only [sinh_zero, sub_zero, sinh_eq] at hv
    apply (le_div_iff₀ (by positivity : 0 < 2*x)).mpr
    linarith only [hv]
  let u := C - exp (x/2)/(exp x-exp (-x)) + 1/(2*x) - model x
  have hex : 2*A*u = residual x + 2*(A-oddPart x)*(evenPart x-model x) +
      2*A*(C-evenPart x) - (E-positivePart x) + (F-derivativePart x) := by
    rw [← hres]
    dsimp only [u, E, F, A]
    field_simp [hx.ne', show exp x-exp (-x) ≠ 0 from
      sub_ne_zero.mpr (exp_lt_exp.mpr (by linarith : -x < x)).ne']
    <;> ring
  have h₁ : |2*(A-oddPart x)*(evenPart x-model x)| ≤ 10*d := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hAb (by norm_num)) hv
      (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h₂ : |2*A*(C-evenPart x)| ≤ 8*d := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hAhi (by norm_num)) hCb
      (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  have hu := (abs_add_le _ _).trans (add_le_add ((abs_sub_le_add _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hres' h₁)) h₂)) hEb)) hF)
  have hA0 : 0 ≤ 2*A := by linarith only [hAlo]
  rw [← hex, abs_mul, abs_of_nonneg hA0] at hu
  have hu' : 2 * |u| ≤ (2*A)*|u| :=
    mul_le_mul_of_nonneg_right (by linarith only [hAlo]) (abs_nonneg u)
  dsimp only [d] at hu
  change |u| ≤ _
  linarith only [hu, hu']

theorem model_continuous : Continuous model := by
  unfold model evaluate
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_id.pow j)

/-- The constant part drops out against the zeroth moment. -/
theorem model_variation {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 7/10) :
    |model x - 7/4| ≤ 3/10 := by
  let c : List ℚ := [1/48, 9/32, -7/11520, 1/512, 31/1935360, 23/61440, -127/309657600, -153/4587520, 73/7007109120, 16843/4954521600]
  have he : model x - 7/4 = x * evaluate c x := by
    norm_num [model, evaluate, c, Finset.sum_range_succ]
    ring
  have h : |evaluate c x| ≤ 2/5 :=
    (abs_evaluate_le _ (by rw [abs_of_nonneg hx]; linarith)).trans
      (by norm_num [c, Finset.sum_range_succ])
  rw [he, abs_mul, abs_of_nonneg hx]
  exact (mul_le_mul hb h (abs_nonneg _) (by norm_num)).trans (by norm_num)

end

end WeilF1.FirstReturnKernel
