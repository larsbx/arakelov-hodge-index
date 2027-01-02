import ArakelovHodge.N6Table
import ArakelovHodge.FirstReturnTransfer

/-!
# Physical integration of the scaled tables

Horner evaluation and a shift of the moment index implement multiplication
by the coordinate without expanding the dense product.
-/

open MeasureTheory Set Polynomial
namespace WeilF1.LogarithmicMoments.Table
noncomputable section

def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::cs, z => c + z * ev cs z

theorem ev_sub (a b : List ℤ) (z : ℝ) : ev (sub a b) z = ev a z - ev b z := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => simp [sub,ev]
    | cons b bs ih =>
      simp only [sub, List.map_cons, ev, Int.cast_neg] at *
      rw [ih]
      ring
  | cons a as ih =>
    cases b with
    | nil => simp [sub, ev]
    | cons b bs =>
      rw [sub,ev,ih,ev,ev,Int.cast_sub]
      ring

def ip : List ℤ → ℚ[X]
  | [] => 0
  | c::cs => C (c:ℚ) + X * ip cs

theorem eval_ip (a : List ℤ) (z : ℝ) :
    ((ip a).map (algebraMap ℚ ℝ)).eval z = ev a z := by
  induction a with
  | nil => simp [ip,ev]
  | cons a as ih => simp [ip, ev, ih]

theorem exists_centred (p : ℚ[X]) :
    ∃ c : List ℚ, ∀ z, centred c z = (p.map (algebraMap ℚ ℝ)).eval z := by
  let n := p.natDegree + 1
  let c := List.ofFn (fun i : Fin n => p.coeff i)
  refine ⟨c, fun z => ?_⟩
  have hd : (p.map (algebraMap ℚ ℝ)).natDegree < n :=
    lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hd, centred, show c.length = n by simp only [c,List.length_ofFn]]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i < c.length := by simpa only [c,List.length_ofFn] using Finset.mem_range.mp hi
  rw [getElem!_pos c i h, coeff_map]
  simp only [c,List.getElem_ofFn]
  rfl

def rowP (a : List ℤ) (t : ℝ) := ev a (coord t)

theorem row_cont (a : List ℤ) : Continuous (rowP a) := by
  unfold rowP
  simp_rw [← eval_ip]
  exact Polynomial.continuous _ |>.comp (show Continuous coord by unfold coord; fun_prop)

def I := Icc (0:ℝ) width
def J := Icc (7/1000:ℝ) (693/1000)

theorem mid_subset : J ⊆ I := Icc_subset_Icc (by norm_num) (by norm_num [width])

theorem coord_cont : Continuous coord := by unfold coord; fun_prop

theorem dot_int {a b : ℝ} (w : ℕ → ℤ)
    (hw : ∀ k < 113, (∫ t in Icc a b, coord t ^ k) = (w k : ℝ) / wd)
    (p : List ℤ) (k : ℕ) (hk : k + p.length ≤ 113) :
    (∫ t in Icc a b, coord t ^ k * rowP p t) = (dot w p k : ℝ)/wd := by
  induction p generalizing k with
  | nil => simp [rowP,ev,dot]
  | cons c cs ih =>
    rw [List.length_cons] at hk
    have he (t : ℝ) : coord t ^ k * rowP (c::cs) t =
        (c:ℝ)*coord t^k + coord t^(k+1)*rowP cs t := by
      simp only [rowP,ev,pow_succ]
      ring
    simp_rw [he]
    erw [integral_add ((coord_cont.pow k).integrableOn_Icc.const_mul _)
      (((coord_cont.pow (k+1)).mul (row_cont cs)).integrableOn_Icc), integral_const_mul,
      hw k (by omega), ih _ (by omega), dot]
    rw [show (if c = 0 then 0 else c*w k) = c*w k by by_cases hc : c = 0 <;> simp [hc]]
    push_cast
    ring

theorem bil_int {a b : ℝ} (w : ℕ → ℤ)
    (hw : ∀ k < 113, (∫ t in Icc a b, coord t ^ k) = (w k : ℝ) / wd)
    (p q : List ℤ) (k : ℕ) (hk : k + p.length + q.length ≤ 114) :
    (∫ t in Icc a b, coord t ^ k * rowP p t * rowP q t) = (bil w q p k : ℝ)/wd := by
  induction p generalizing k with
  | nil => simp [rowP,ev,bil]
  | cons c cs ih =>
    rw [List.length_cons] at hk
    have he (t : ℝ) : coord t ^ k * rowP (c::cs) t * rowP q t =
        (c:ℝ)*(coord t^k * rowP q t) + coord t^(k+1)*rowP cs t*rowP q t := by
      simp only [rowP,ev,pow_succ]
      ring
    simp_rw [he]
    erw [integral_add (((coord_cont.pow k).mul (row_cont q)).integrableOn_Icc.const_mul _)
      ((((coord_cont.pow (k+1)).mul (row_cont cs)).mul (row_cont q)).integrableOn_Icc),
      integral_const_mul, dot_int w hw q k (by omega), ih _ (by omega), bil]
    rw [show (if c = 0 then 0 else c*dot w q k) = c*dot w q k by by_cases hc : c = 0 <;> simp [hc]]
    push_cast
    ring

def monQ (a b : ℚ) (k : ℕ) :=
  (7/20) * (((20/7*b-1)^(k+1) - (20/7*a-1)^(k+1))/(k+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem moment_check : ∀ k : Fin 113,
    monQ 0 (7/10) k = (total k : ℚ)/wd ∧
    monQ (7/1000) (693/1000) k = (mid k : ℚ)/wd := by decide +kernel

theorem mon_integral {a b : ℚ} (hab : a ≤ b) (k : ℕ) :
    (∫ t in Icc (a:ℝ) (b:ℝ), coord t^k) = (monQ a b k : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show (a:ℝ) ≤ b by exact_mod_cast hab)]
  simp_rw [show ∀ t, coord t = 20/7*t-1 from fun t => by unfold coord width; ring]
  rw [intervalIntegral.integral_comp_mul_sub (fun x : ℝ => x^k)
    (by norm_num : (20/7:ℝ) ≠ 0) 1, smul_eq_mul, integral_pow,
    show (20/7:ℝ)⁻¹ = 7/20 by norm_num]
  unfold monQ
  push_cast
  rfl

theorem int_total (p q : List ℤ) (h : p.length + q.length ≤ 114) :
    (∫ t in I, rowP p t * rowP q t) = (bil total q p 0 : ℝ)/wd := by
  have hw (k : ℕ) (hk : k < 113) :
      (∫ t in Icc 0 width, coord t ^ k) = (total k : ℝ)/wd := by
    have he := mon_integral (a := 0) (b := 7/10) (by norm_num) k
    rw [(moment_check ⟨k,hk⟩).1] at he
    push_cast at he
    exact he
  simpa only [I,pow_zero,one_mul] using bil_int total hw p q 0 (by omega)

theorem int_mid (p q : List ℤ) (h : p.length + q.length ≤ 114) :
    (∫ t in J, rowP p t * rowP q t) = (bil mid q p 0 : ℝ)/wd := by
  have hw (k : ℕ) (hk : k < 113) :
      (∫ t in Icc (7/1000) (693/1000), coord t ^ k) = (mid k : ℝ)/wd := by
    have he := mon_integral (a := 7/1000) (b := 693/1000) (by norm_num) k
    rw [(moment_check ⟨k,hk⟩).2] at he
    push_cast at he
    exact he
  simpa only [J,pow_zero,one_mul] using bil_int mid hw p q 0 (by omega)

end
end WeilF1.LogarithmicMoments.Table
