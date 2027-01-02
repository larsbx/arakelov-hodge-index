import ArakelovHodge.N6Witness

namespace WeilF1.LogarithmicMoments.Table
noncomputable section

/-- The classical normalization, with Pₙ(1) = 1. -/
def legendre (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | n+2 => ((2*(n:ℝ)+3)*z*legendre z (n+1) - (n+1:ℝ)*legendre z n)/(n+2:ℝ)

private def times (c : ℤ) (a : List ℤ) := a.map (c * ·)

private theorem ev_times (c : ℤ) (a : List ℤ) (z : ℝ) :
    ev (times c a) z = c * ev a z := by
  induction a with
  | nil => simp [times,ev]
  | cons b bs ih =>
    rw [show times c (b::bs) = (c*b)::times c bs from rfl,ev,ev,ih,Int.cast_mul]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem recurrence : basis[0]! = [den] ∧ basis[1]! = [0,den] ∧
    ∀ n : Fin 31, times (n.val+2) basis[n.val+2]! =
      sub (0 :: times (2*(n.val:ℤ)+3) basis[n.val+1]!) (times (n.val+1) basis[n.val]!) := by
  decide +kernel

theorem legendre_eval (z : ℝ) (n : ℕ) (hn : n < 33) :
    ev basis[n]! z = (den:ℝ) * legendre z n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [recurrence.1,ev,legendre]
    | 1 => simp [recurrence.2.1,ev,legendre,mul_comm]
    | n+2 =>
      have h := congrArg (fun a => ev a z) (recurrence.2.2 ⟨n,by omega⟩)
      simp only [Fin.val_mk,ev_times,ev_sub,ev,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        Int.cast_zero, Int.cast_ofNat] at h
      rw [ih (n+1) (by omega) (by omega), ih n (by omega) (by omega)] at h
      rw [legendre,← mul_div_assoc,eq_div_iff (by positivity : (n:ℝ)+2 ≠ 0)]
      linear_combination h

/-- Degrees 0,2,…,32 and 1,3,…,31 in physical coordinates. -/
theorem shifted_legendre (i : Modes) (t : ℝ) : p i t = legendre (coord t) (deg i) := by
  have hd : (den:ℝ) ≠ 0 := by exact_mod_cast denominators.1.ne'
  rw [p,rowP,P,legendre_eval _ _ (deg_lt i),mul_div_cancel_left₀ _ hd]

end
end WeilF1.LogarithmicMoments.Table
