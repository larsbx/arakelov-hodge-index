import ArakelovHodge.N6Response

/-!
# Expansion after polynomial subtraction

The mixed term depends only on the residual because the high row
annihilates every polynomial of degree at most 32.
-/

open MeasureTheory Set Matrix
namespace WeilF1.LogarithmicMoments.Table
noncomputable section
open Operator

theorem smooth_p (i : Modes) : ContDiff ℝ 1 (p i) := by
  change ContDiff ℝ 1 (fun t => rowP (P i) t / den)
  simp only [div_eq_mul_inv]
  exact (smooth_rowP _).mul contDiff_const

theorem smooth_mix (x : Modes → ℝ) : ContDiff ℝ 1 (mix x p) := by
  unfold mix
  exact ContDiff.sum fun i _ => contDiff_const.mul (smooth_p i)

theorem form_col (h : ∀ i, Formula.check (deg i)) (i j : Modes) :
    entries p q i j = form (p i) (p j) := by
  change (∫ t in Table.I, p i t * q j t) = ∫ t in Table.I, p i t * Operator.T (p j) t
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [apply_col j (h j) ht]

theorem low_symm (h : ∀ i, Formula.check (deg i)) : (entries p q).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [form_col h,form_col h,symmetric (smooth_p j) (smooth_p i)]

theorem apply_mix (h : ∀ i, Formula.check (deg i)) (x : Modes → ℝ)
    {t : ℝ} (ht : t ∈ Table.I) : Operator.T (mix x p) t = mix x q t := by
  unfold mix
  rw [T_sum _ x p smooth_p ht]
  exact Finset.sum_congr rfl fun i _ => by rw [apply_col i (h i) ht]

theorem ri (i : Modes) : IntegrableOn (r i) Table.I := by
  have h := split_int (show IntegrableOn (rowP (R i)) Table.I from (row_cont _).integrableOn_Icc)
    (show IntegrableOn (rowP (sub (R i) (B i))) Table.I from (row_cont _).integrableOn_Icc)
  exact h.1.div_const (den:ℝ)

theorem mix_sq (x : Modes → ℝ) :
    IntegrableOn (fun t => mix x r t ^ 2) Table.I := by
  have he (t : ℝ) : mix x r t ^ 2 =
      ∑ i, ∑ j, (x i*x j) * (r i t * r j t) := by
    unfold mix
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (residual_entry i j).1.const_mul _

theorem mix_int {u : ℝ → ℝ} (hu : Continuous u) (x : Modes → ℝ) :
    IntegrableOn (fun t => u t * mix x r t) Table.I := by
  have hi : IntegrableOn (mix x r) Table.I := integrable_finsetSum _ fun i _ =>
    (ri i).const_mul _
  obtain ⟨M,hM⟩ := (show IsCompact Table.I from isCompact_Icc).exists_bound_of_continuousOn hu.continuousOn
  apply Integrable.bdd_mul hi hu.aestronglyMeasurable (c := M)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact hM t ht


theorem coord_orthogonal {u : ℝ → ℝ} (hu : Continuous u)
    (hm : ∀ k < 33, (∫ t in Table.I, u t * t^k) = 0)
    {n : ℕ} (hn : n < 33) : (∫ t in Table.I, u t * coord t ^ n) = 0 := by
  let a := fun j : ℕ => (2/width)^j * (-1:ℝ)^(n-j) * n.choose j
  have he (t : ℝ) : u t * coord t ^ n = ∑ j ∈ Finset.range (n+1), a j * (u t * t^j) := by
    rw [show coord t = (2/width)*t + (-1) by unfold coord; ring,add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    unfold a
    ring
  simp_rw [he]
  have hi (j : ℕ) : IntegrableOn (fun t => a j * (u t * t^j)) Table.I :=
    (show Continuous (fun t => a j * (u t * t^j)) by fun_prop).integrableOn_Icc
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul,hm j (by have := Finset.mem_range.mp hj; omega),mul_zero]

theorem lift_orthogonal {u : ℝ → ℝ} (hu : Continuous u)
    (hm : ∀ k < 33, (∫ t in Table.I, u t * t^k) = 0)
    (a : List ℤ) (ha : a.length ≤ 33) :
    (∫ t in Table.I, u t * rowP a t) = 0 := by
  simp_rw [rowP,ev_as_sum,Finset.mul_sum,
    show ∀ j : ℕ, ∀ t : ℝ, u t * ((a[j]! : ℝ)*coord t^j) =
      (a[j]! : ℝ) * (u t * coord t^j) from fun _ _ => by ring]
  have hi (j : ℕ) : IntegrableOn (fun t => (a[j]! : ℝ) * (u t * coord t^j)) Table.I :=
    (continuous_const.mul (hu.mul (coord_cont.pow j))).integrableOn_Icc
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul,coord_orthogonal hu hm ((Finset.mem_range.mp hj).trans_le ha),mul_zero]

def lowPart (x : Modes → ℝ) (t : ℝ) :=
  ∑ i, (x i / den) * rowP project[deg i]! t

theorem mixed (h : ∀ i, Formula.check (deg i)) (x : Modes → ℝ)
    {u : ℝ → ℝ} (hu : Continuous u) (hm : ∀ k < 33, (∫ t in Table.I, u t * t^k) = 0) :
    form u (mix x p) = pairing u (mix x r) := by
  have he {t : ℝ} (ht : t ∈ Table.I) :
      Operator.T (mix x p) t = mix x r t + lowPart x t := by
    rw [apply_mix h x ht,mix,mix,lowPart,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [rem_eq]
    ring
  have hi (i : Modes) : IntegrableOn (fun t => (x i / den) * (u t * rowP project[deg i]! t)) Table.I :=
    (continuous_const.mul (hu.mul (row_cont _))).integrableOn_Icc
  have hc : Continuous (lowPart x) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (row_cont _)
  have hz : (∫ t in Table.I, u t * lowPart x t) = 0 := by
    simp_rw [lowPart, Finset.mul_sum,
      show ∀ i t, u t * (x i / den * rowP project[deg i]! t) =
        x i / den * (u t * rowP project[deg i]! t) from fun _ _ => by ring]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul,lift_orthogonal hu hm _
      (sizes ⟨deg i,deg_lt i⟩).2.2.1, mul_zero]
  change (∫ t in Table.I, u t * Operator.T (mix x p) t) = ∫ t in Table.I, u t * mix x r t
  have hi' : IntegrableOn (fun t => u t * lowPart x t) Table.I := (hu.mul hc).integrableOn_Icc
  calc
    _ = ∫ t in Table.I, u t * mix x r t + u t * lowPart x t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [he ht,mul_add]
    _ = _ := by rw [integral_add (mix_int hu x) hi', hz,add_zero]

theorem projected_expansion (h : ∀ i, Formula.check (deg i)) (x : Modes → ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : ∀ k < 33, (∫ t in Table.I, (f t - mix x p t) * t^k) = 0) :
    comparison f = pairing (mix x p) (mix x q) +
      2 * pairing (f - mix x p) (mix x r) + comparison (f - mix x p) := by
  have hv := smooth_mix x
  have hu : ContDiff ℝ 1 (f - mix x p) := hf.sub hv
  have hs := expand hu hv
  have he : form (mix x p) (mix x p) = pairing (mix x p) (mix x q) := by
    change (∫ t in Table.I, mix x p t * Operator.T (mix x p) t) = ∫ t in Table.I, mix x p t * mix x q t
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [apply_mix h x ht]
  rw [sub_add_cancel,he,mixed h x hu.continuous hm] at hs
  exact hs

end
end WeilF1.LogarithmicMoments.Table
