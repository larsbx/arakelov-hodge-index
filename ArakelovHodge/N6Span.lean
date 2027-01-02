import ArakelovHodge.N6Witness
import ArakelovHodge.InverseGram

/-!
# Coverage of the ordinary moments

Triangular elimination spans the centred powers. The physical Gram system
then matches the moments of an arbitrary continuous input.
-/

open MeasureTheory Set Matrix
namespace WeilF1.LogarithmicMoments.Table
noncomputable section

def spanP : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ∃ x, mix x p = g}
  zero_mem' := ⟨0, by ext t; simp [mix]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, by ext t; simp [mix,add_mul,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨a • x, by ext t; simp only [mix,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]⟩

theorem col_mem (i : Modes) : rowP (P i) ∈ spanP := by
  have h : p i ∈ spanP := by
    classical
    exact ⟨fun j => if i = j then 1 else 0, by ext t; simp [mix]⟩
  have hd : (den:ℝ) ≠ 0 := by exact_mod_cast denominators.1.ne'
  have he : (den:ℝ) • p i = rowP (P i) := by
    ext t
    simp only [Pi.smul_apply,smul_eq_mul,p]
    field_simp
  exact he ▸ spanP.smul_mem (den:ℝ) h

theorem deg_onto {n : ℕ} (hn : n < 33) : ∃ i, deg i = n := by
  by_cases h : n % 2 = 0
  · exact ⟨.inl ⟨n/2,by omega⟩, by simp [deg]; omega⟩
  · exact ⟨.inr ⟨n/2,by omega⟩, by simp [deg]; omega⟩

private theorem peel (a : List ℤ) (k n : ℕ) (hl : a.length = n+1)
    (h : ∀ j < k+n, (fun t => coord t ^ j) ∈ spanP) :
    (fun t => coord t^k * rowP a t - (a[n]! : ℝ) * coord t^(k+n)) ∈ spanP := by
  induction a generalizing k n with
  | nil => simp at hl
  | cons c cs ih =>
    cases n with
    | zero =>
      have : cs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst cs
      simp [rowP,ev,mul_comm]
      exact spanP.zero_mem
    | succ n =>
      have hh := ih (k+1) n (by simpa using hl) (by intro j hj; apply h; omega)
      have hc := spanP.smul_mem (c:ℝ) (h k (by omega))
      convert spanP.add_mem hc hh using 1
      ext t
      simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,rowP,ev,
        show k+1+n = k+(n+1) by omega, List.getElem!_cons_succ, pow_succ]
      ring

theorem coord_mem_span (n : ℕ) (hn : n < 33) : (fun t => coord t ^ n) ∈ spanP := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨i,rfl⟩ := deg_onto hn
    have hs := sizes ⟨deg i,deg_lt i⟩
    have hh := peel (P i) 0 (deg i) hs.1 (by intro j hj; apply ih j (by omega); omega)
    simp only [pow_zero,one_mul,zero_add] at hh
    let c := ((P i)[deg i]! : ℝ)
    have hc : c ≠ 0 := by unfold c; exact_mod_cast (show (P i)[deg i]! ≠ 0 from hs.2.2.2.2)
    have hd := spanP.smul_mem c⁻¹ (spanP.sub_mem (col_mem i) hh)
    convert hd using 1
    ext t
    change coord t ^ deg i = c⁻¹ * (rowP (P i) t - (rowP (P i) t - c * coord t ^ deg i))
    rw [sub_sub_cancel, inv_mul_cancel_left₀ hc]

theorem physical_mem (n : ℕ) (hn : n < 33) : (fun t : ℝ => t ^ n) ∈ spanP := by
  let c := fun i : ℕ => (width/2)^n * n.choose i
  have he : (fun t : ℝ => t^n) =
      ∑ i ∈ Finset.range (n+1), c i • (fun t => coord t ^ i) := by
    ext t
    have hv : t = width/2 * (coord t + 1) := by unfold coord width; ring
    conv_lhs => rw [hv,mul_pow,add_pow,Finset.mul_sum]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, Pi.smul_apply, smul_eq_mul,one_pow]
    ring
  rw [he]
  exact spanP.sum_mem fun i hi => spanP.smul_mem _ (coord_mem_span i
    (by have := Finset.mem_range.mp hi; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
open Geometry.Plane in
theorem cover (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ x : Modes → ℝ, ∀ k < 33, (∫ t in I, (f t - mix x p t) * t^k) = 0 := by
  let G := momentGram 0 width 33
  let b := fun i : Fin 33 => ∫ t in I, f t * t ^ i.val
  let y := G⁻¹ *ᵥ b
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr
    ((momentGram_posDef (n := 33) 0 width_pos).det_pos.ne')
  have hy : G *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv G hu,one_mulVec]
  have hm : (∑ i : Fin 33, y i • (fun t : ℝ => t ^ i.val)) ∈ spanP :=
    spanP.sum_mem fun i _ => spanP.smul_mem _ (physical_mem i.val i.isLt)
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,fun k hk => ?_⟩
  have h (t : ℝ) : (f t - mix x p t)*t^k =
      f t*t^k - ∑ i : Fin 33, y i * (t^k * t^i.val) := by
    rw [hx,Finset.sum_apply,sub_mul,Finset.sum_mul]
    apply congrArg (fun r : ℝ => f t*t^k - r)
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hi (i : Fin 33) : IntegrableOn (fun t : ℝ => y i * (t^k * t^i.val)) I :=
    (show Continuous (fun t : ℝ => y i * (t^k * t^i.val)) by fun_prop).integrableOn_Icc
  simp_rw [h]
  have hf' : IntegrableOn (fun t => f t * t^k) I := (hf.mul (continuous_id.pow k)).integrableOn_Icc
  rw [integral_sub hf'
    (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ (fun i _ => hi i),
    sub_eq_zero]
  change b ⟨k,hk⟩ = _
  rw [← hy]
  change (∑ i, G ⟨k,hk⟩ i * y i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  simp only [G,momentGram,responseGram,Matrix.of_apply,zero_add,I,mul_comm]

end
end WeilF1.LogarithmicMoments.Table
