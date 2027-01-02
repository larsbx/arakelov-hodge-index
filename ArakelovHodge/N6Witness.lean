import ArakelovHodge.N6Integral

/-!
# Three-cell witnesses for the adjusted density

The edge column B is subtracted on both outer cells. All four source
tables share the denominator den.
-/

open MeasureTheory Set Polynomial
namespace WeilF1.LogarithmicMoments.Table
noncomputable section

def deg : Modes → ℕ := Sum.elim (fun i => 2*i.val) (fun i => 2*i.val+1)
theorem deg_lt (i : Modes) : deg i < 33 := by
  cases i <;> simp [deg] <;> omega

def P (i : Modes) := basis[deg i]!
def Q (i : Modes) := response[deg i]!
def B (i : Modes) := charge[deg i]!
def R (i : Modes) := sub (Q i) project[deg i]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sizes : ∀ i : Fin 33,
    basis[i.val]!.length = i.val+1 ∧ charge[i.val]!.length = i.val+1 ∧
    project[i.val]!.length ≤ 33 ∧ response[i.val]!.length ≤ 57 ∧
    (basis[i.val]!)[i.val]! ≠ 0 := by decide +kernel

theorem sub_len (a b : List ℤ) : (sub a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [sub]
  | cons a as ih =>
    cases b with
    | nil => simp [sub]
    | cons b bs => rw [sub, List.length_cons, ih, List.length_cons, List.length_cons]; omega

theorem lengths (i : Modes) : (P i).length ≤ 33 ∧ (Q i).length ≤ 57 ∧
    (B i).length ≤ 33 ∧ (R i).length ≤ 57 ∧ (sub (R i) (B i)).length ≤ 57 := by
  have h := sizes ⟨deg i, deg_lt i⟩
  have hi := deg_lt i
  dsimp only at h
  simp only [P,Q,R,B,sub_len]
  omega

instance decidableJ (t : ℝ) : Decidable (t ∈ J) := Classical.propDecidable _

def piece (a b : List ℤ) (t : ℝ) := if t ∈ J then rowP a t else rowP b t
def p (i : Modes) (t : ℝ) := rowP (P i) t / den
def q (i : Modes) (t : ℝ) := piece (Q i) (sub (Q i) (B i)) t / den
def r (i : Modes) (t : ℝ) := piece (R i) (sub (R i) (B i)) t / den

theorem rem_eq (i : Modes) (t : ℝ) :
    r i t = q i t - rowP project[deg i]! t / den := by
  unfold r q piece R rowP
  split <;> simp only [ev_sub] <;> ring

theorem dot_sub (p : List ℤ) (k : ℕ) :
    dot outer p k = dot total p k - dot mid p k := by
  induction p generalizing k with
  | nil => simp [dot]
  | cons c cs ih =>
    simp only [dot, ih, outer]
    split <;> ring

theorem bil_sub (p q : List ℤ) (k : ℕ) :
    bil outer q p k = bil total q p k - bil mid q p k := by
  induction p generalizing k with
  | nil => simp [bil]
  | cons c cs ih =>
    simp only [bil, ih, dot_sub]
    split <;> ring

theorem split_int {f g : ℝ → ℝ} (hf : IntegrableOn f I) (hg : IntegrableOn g I) :
    IntegrableOn (fun t => if t ∈ J then f t else g t) I ∧
    (∫ t in I, if t ∈ J then f t else g t) =
      (∫ t in J, f t) + ((∫ t in I, g t) - ∫ t in J, g t) := by
  classical
  have hm : MeasurableSet J := measurableSet_Icc
  have he : (fun t => if t ∈ J then f t else g t) =
      fun t => J.indicator f t + (g t - J.indicator g t) := by
    funext t
    by_cases h : t ∈ J <;> simp [h]
  rw [he]
  refine ⟨(hf.indicator hm).add (hg.sub (hg.indicator hm)), ?_⟩
  erw [integral_add (hf.indicator hm) (hg.sub (hg.indicator hm)), integral_sub hg
    (hg.indicator hm), integral_indicator hm, integral_indicator hm,
    Measure.restrict_restrict_of_subset mid_subset]

theorem mul_int (a b : List ℤ) :
    IntegrableOn (fun t => rowP a t * rowP b t) I :=
  ((row_cont a).mul (row_cont b)).integrableOn_Icc

theorem low_entry (i j : Modes) :
    IntegrableOn (fun t => p i t * q j t) I ∧
    pairing (p i) (q j) =
      ((bil total (Q j) (P i) 0 : ℝ) - bil outer (B j) (P i) 0) / wd / (den:ℝ)^2 := by
  let f := fun t => rowP (P i) t * rowP (Q j) t
  let g := fun t => rowP (P i) t * rowP (B j) t
  have hf : IntegrableOn f I := mul_int _ _
  have hg : IntegrableOn g I := mul_int _ _
  have h := split_int hf (show IntegrableOn (fun t => f t - g t) I from hf.sub hg)
  have he : (fun t => p i t * q j t) =
      fun t => (if t ∈ J then f t else f t - g t) / (den:ℝ)^2 := by
    funext t
    unfold p q piece f g rowP
    simp only [ev_sub]
    split <;> ring
  unfold pairing
  rw [he]
  refine ⟨h.1.div_const _, ?_⟩
  change (∫ t in I, (if t ∈ J then f t else f t-g t) / (den:ℝ)^2) = _
  rw [integral_div, h.2, integral_sub hf hg, integral_sub (hf.mono_set mid_subset)
    (hg.mono_set mid_subset)]
  unfold f g
  rw [int_total _ _ (by have := lengths i; have := lengths j; omega),
      int_total _ _ (by have := lengths i; have := lengths j; omega)]
  rw [int_mid (P i) (B j) (by have := lengths i; have := lengths j; omega), bil_sub]
  push_cast
  ring

theorem residual_entry (i j : Modes) :
    IntegrableOn (fun t => r i t * r j t) I ∧
    pairing (r i) (r j) =
      ((bil mid (R j) (R i) 0 : ℝ) +
      bil outer (sub (R j) (B j)) (sub (R i) (B i)) 0) / wd / (den:ℝ)^2 := by
  let f := fun t => rowP (R i) t * rowP (R j) t
  let g := fun t => rowP (sub (R i) (B i)) t * rowP (sub (R j) (B j)) t
  have hf : IntegrableOn f I := mul_int _ _
  have hg : IntegrableOn g I := mul_int _ _
  have h := split_int hf hg
  have he : (fun t => r i t * r j t) =
      fun t => (if t ∈ J then f t else g t) / (den:ℝ)^2 := by
    funext t
    unfold r piece f g
    split <;> ring
  unfold pairing
  rw [he]
  refine ⟨h.1.div_const _, ?_⟩
  change (∫ t in I, (if t ∈ J then f t else g t) / (den:ℝ)^2) = _
  rw [integral_div, h.2]
  unfold f g
  have hi := lengths i
  have hj := lengths j
  rw [int_total _ _ (by omega), int_mid _ _ (by omega), int_mid _ _ (by omega), bil_sub]
  push_cast
  ring

def densPoly (a b c d : List ℤ) : ℚ[X] :=
  (ip a * ip b - C 10 * (ip c * ip d)) * C (((den:ℚ)^2)⁻¹)

theorem dens_eval (a b c d : List ℤ) (t : ℝ) :
    ((densPoly a b c d).map (algebraMap ℚ ℝ)).eval (coord t) =
      rowP a t / den * (rowP b t / den) -
      10 * (rowP c t / den * (rowP d t / den)) := by
  simp only [densPoly, Polynomial.map_mul, Polynomial.map_sub, map_C, eval_mul, eval_sub, eval_C, eval_ip, rowP]
  simp [div_eq_mul_inv]
  ring

theorem cell_witness (i j : Modes) :
    CellWitness (density p q r i j) (value (deg i) (deg j)) := by
  obtain ⟨a,ha⟩ := exists_centred (densPoly (P i) (sub (Q j) (B j))
    (sub (R i) (B i)) (sub (R j) (B j)))
  obtain ⟨b,hb⟩ := exists_centred (densPoly (P i) (Q j) (R i) (R j))
  have h₀ (t : ℝ) (h : t ∉ J) : density p q r i j t = centred a (coord t) := by
    rw [ha,dens_eval]
    simp only [density,p,q,r,piece,ite_eq_right h]
  have hl (t : ℝ) (ht : t ∈ Ioo 0 (7/1000)) : density p q r i j t = centred a (coord t) :=
    h₀ t fun h => ht.2.not_ge h.1
  have hr (t : ℝ) (ht : t ∈ Ioo (693/1000) width) : density p q r i j t = centred a (coord t) :=
    h₀ t fun h => ht.1.not_ge h.2
  have hm (t : ℝ) (ht : t ∈ Ioo (7/1000) (693/1000)) : density p q r i j t = centred b (coord t) := by
    rw [hb,dens_eval]
    simp only [density,p,q,r,piece,ite_eq_left (show t ∈ J from ⟨ht.1.le,ht.2.le⟩)]
  refine ⟨a,b,a,hl,hm,hr,?_⟩
  obtain ⟨hp,hp'⟩ := low_entry i j
  obtain ⟨hs,hs'⟩ := residual_entry i j
  have hi : IntegrableOn (density p q r i j) (Icc 0 width) := hp.sub (hs.const_mul _)
  have h := cells_integral hi a b a hl hm hr
  unfold density at h
  unfold I at hp hs
  rw [integral_sub hp (hs.const_mul 10), integral_const_mul] at h
  apply (Rat.cast_injective (α := ℝ))
  rw [← h]
  change pairing (p i) (q j) - 10 * pairing (r i) (r j) = _
  rw [hp',hs',value,entry]
  simp only [P,Q,B,R,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end WeilF1.LogarithmicMoments.Table
