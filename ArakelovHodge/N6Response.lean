import ArakelovHodge.N6Operator
import ArakelovHodge.N6Formula
import ArakelovHodge.N6Witness

open MeasureTheory Set Finset
namespace WeilF1.LogarithmicMoments.Table
noncomputable section
open Operator Formula

theorem ev_as_sum (a : List ℤ) (z : ℝ) :
    ev a z = ∑ j ∈ range a.length, (a[j]! : ℝ) * z^j := by
  induction a with
  | nil => simp [ev]
  | cons c cs ih =>
    rw [ev,ih,List.length_cons,Finset.sum_range_succ',Finset.mul_sum,add_comm]
    simp only [pow_zero,mul_one, List.getElem!_cons_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [List.getElem!_cons_succ,pow_succ]
    ring

def monRow (j : ℕ) (t : ℝ) := coord t ^ j
theorem smooth_mon (j : ℕ) : ContDiff ℝ 1 (monRow j) := by
  unfold monRow coord
  fun_prop

theorem change_coord (g : ℝ → ℝ) :
    (∫ s in Table.I, g (coord s)) = 7/20 * ∫ z in (-1:ℝ)..1, g z := by
  unfold Table.I
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le]
  simp_rw [show ∀ t, coord t = 20/7*t-1 from fun t => by unfold coord width; ring]
  rw [intervalIntegral.integral_comp_mul_sub g (by norm_num : (20/7:ℝ) ≠ 0),smul_eq_mul]
  norm_num [width]

theorem T_mon (j : ℕ) {t : ℝ} (ht : t ∈ Table.I) :
    T (monRow j) t = atZ (image j) (coord t) - edge |coord t| * monRow j t := by
  let z := coord t
  have hz : z ∈ Icc (-1) 1 := abs_le.mp (coord_mem ht).2
  have hd (s : ℝ) : |t-s| = 7/20 * |z-coord s| := by
    rw [show t-s = 7/20 * (z-coord s) by unfold z coord width; ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<7/20)]
  have hs : (∫ s in Table.I, dd (monRow j) t s) =
      (∫ y in (-1:ℝ)..1, (z^j-y^j)/|z-y|)/2 := by
    have h (s : ℝ) : dd (monRow j) t s =
        (10/7)*((z^j-coord s^j)/|z-coord s|) := by
      rw [dd,hd]
      change (z^j-coord s^j)/(2*(7/20*|z-coord s|)) = _
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    simp_rw [h]
    rw [integral_const_mul,change_coord (fun y => (z^j-y^j)/|z-y|)]
    ring
  have hk : (∫ s in Table.I, ker (monRow j) t s) = atZ (conv j) z := by
    unfold ker monRow
    simp_rw [hd]
    exact (change_coord (fun y => FirstReturnKernel.model (7/20*|z-y|)*y^j)).trans
      (conv_eval j hz).symm
  rw [T,show flux (monRow j) t = fun s => dd (monRow j) t s + ker (monRow j) t s from rfl,
    integral_add (dd_int (smooth_mon j) ht) (ker_cont (smooth_mon j).continuous t).integrableOn_Icc,
    image,at_add,at_add,singular_eval j hz,pot_eval]
  change (∫ s in Table.I, dd (monRow j) t s) + (∫ s in Table.I, ker (monRow j) t s) + _ = _
  rw [hs,hk,weight]
  unfold monRow z
  ring

theorem smooth_rowP (a : List ℤ) : ContDiff ℝ 1 (rowP a) := by
  have h : rowP a = fun t => ∑ j ∈ range a.length, (a[j]! : ℝ)*monRow j t :=
    funext fun t => ev_as_sum a (coord t)
  rw [h]
  exact ContDiff.sum fun j _ => contDiff_const.mul (smooth_mon j)

end
end WeilF1.LogarithmicMoments.Table
