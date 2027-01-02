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
    Operator.T (monRow j) t = atZ (Formula.image j) (coord t) - edge |coord t| * monRow j t := by
  let z := coord t
  have hz : z ∈ Set.Icc (-1) 1 := abs_le.mp (coord_mem ht).2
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
  rw [Operator.T,show flux (monRow j) t = fun s => dd (monRow j) t s + ker (monRow j) t s from rfl,
    integral_add (dd_int (smooth_mon j) ht) (ker_cont (smooth_mon j).continuous t).integrableOn_Icc,
    Formula.image,at_add,at_add,singular_eval j hz,pot_eval]
  change (∫ s in Table.I, dd (monRow j) t s) + (∫ s in Table.I, ker (monRow j) t s) + _ = _
  rw [hs,hk,weight]
  unfold monRow z
  ring

theorem smooth_rowP (a : List ℤ) : ContDiff ℝ 1 (rowP a) := by
  have h : rowP a = fun t => ∑ j ∈ range a.length, (a[j]! : ℝ)*monRow j t :=
    funext fun t => ev_as_sum a (coord t)
  rw [h]
  exact ContDiff.sum fun j _ => contDiff_const.mul (smooth_mon j)


theorem at_cast (a : List ℤ) (z : ℝ) :
    atZ (a.map (fun c : ℤ => (c:ℚ))) z = ev a z := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,atZ,ev,ih]
    push_cast
    rfl

theorem T_row (a : List ℤ) {t : ℝ} (ht : t ∈ Table.I) :
    Operator.T (rowP a) t = atZ (combine a) (coord t) - edge |coord t| * rowP a t := by
  have h : rowP a = fun u => ∑ j ∈ range a.length, (a[j]! : ℝ)*monRow j u :=
    funext fun u => ev_as_sum a (coord u)
  rw [h,T_sum _ _ monRow smooth_mon ht,combine,at_sm,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [T_mon j ht]
  by_cases hj : a[j]! = 0
  · simp [hj,atZ]
  · rw [ite_eq_right hj,at_scale]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem charge_eq : ∀ i : Fin 33, charge[i.val]!.map (fun c : ℤ => (c:ℚ)) =
    scale (491/1000) (basis[i.val]!.map (fun c : ℤ => (c:ℚ))) := by decide +kernel

theorem apply_col (i : Modes) (hc : Formula.check (deg i)) {t : ℝ} (ht : t ∈ Table.I) :
    Operator.T (p i) t = q i t := by
  have he (a : List ℤ) : rowP a t = atZ (a.map (fun c : ℤ => (c:ℚ))) (coord t) :=
    (at_cast a _).symm
  have hb : rowP (B i) t = 491/1000 * rowP (P i) t := by
    rw [he,he]
    unfold B P
    rw [charge_eq ⟨deg i,deg_lt i⟩, at_scale]
    push_cast
    <;> rfl
  have hj : t ∈ J ↔ ¬49/50 < |coord t| := by
    rw [not_lt,abs_le]
    unfold J coord width
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hq : atZ (combine (P i)) (coord t) = rowP (Q i) t := by
    rw [he]
    exact congrArg (fun v => atZ v (coord t)) hc
  rw [show p i = fun s => (den:ℝ)⁻¹ * rowP (P i) s from funext fun s => by
    unfold p; rw [div_eq_mul_inv,mul_comm], T_const ht _ (smooth_rowP _), T_row _ ht, hq, q,
    piece, show rowP (sub (Q i) (B i)) t = rowP (Q i) t - rowP (B i) t from ev_sub _ _ _,
    hb,edge]
  by_cases h : 49/50 < |coord t|
  · rw [ite_eq_left h,ite_eq_right (show t ∉ J from fun h' => (hj.mp h') h)]
    ring
  · rw [ite_eq_right h,ite_eq_left (hj.mpr h)]
    ring

end
end WeilF1.LogarithmicMoments.Table
