import ArakelovHodge.N6Witness
open Set
namespace WeilF1.LogarithmicMoments.Table
noncomputable section

def alt : List ℤ → List ℤ
  | [] => []
  | a::as => a::(alt as).map (-·)

theorem ev_neg (a : List ℤ) (z : ℝ) : ev (a.map (-·)) z = -ev a z := by
  induction a with
  | nil => simp [ev]
  | cons a as ih =>
    rw [List.map_cons, ev, ev, ih, Int.cast_neg]
    ring

theorem ev_alt (a : List ℤ) (z : ℝ) : ev a (-z) = ev (alt a) z := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [alt,ev,ev,ev_neg,ih]
    ring

def flag (i : Modes) : ℤ := Sum.elim (fun _ => 1) (fun _ => -1) i

def matchesSign (i : Modes) (a : List ℤ) :=
  alt a = a.map (flag i * ·)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_parity (i : Modes) :
    matchesSign i (P i) ∧ matchesSign i (Q i) ∧ matchesSign i (B i) ∧
    matchesSign i project[deg i]! := by
  unfold matchesSign
  cases i with
  | inl k => revert k; decide +kernel
  | inr k => revert k; decide +kernel

theorem reflected {a : List ℤ} {i : Modes} (h : matchesSign i a) (t : ℝ) :
    rowP a (width-t) = (flag i : ℝ) * rowP a t := by
  rw [rowP,rowP,show coord (width-t) = -coord t by unfold coord width; ring,ev_alt,h]
  cases i with
  | inl k => simp [flag]
  | inr k => simp [flag,ev_neg]

theorem all_parity : Parity p ∧ Parity q ∧ Parity r := by
  have hp (i : Modes) (t : ℝ) : p i (width-t) = (flag i : ℝ) * p i t := by
    unfold p
    rw [reflected (table_parity i).1]
    ring
  have hq (i : Modes) (t : ℝ) : q i (width-t) = (flag i : ℝ) * q i t := by
    have h : width-t ∈ J ↔ t ∈ J := by
      simp only [J,width,mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have he (u : ℝ) : rowP (sub (Q i) (B i)) u = rowP (Q i) u - rowP (B i) u :=
      ev_sub _ _ _
    simp only [q,piece,h,he,reflected (table_parity i).2.1,reflected (table_parity i).2.2.1]
    split <;> ring
  have hr (i : Modes) (t : ℝ) : r i (width-t) = (flag i : ℝ) * r i t := by
    rw [rem_eq,rem_eq,hq,reflected (table_parity i).2.2.2]
    ring
  exact ⟨⟨fun i t => by simpa [flag] using hp (.inl i) t,
           fun i t => by simpa [flag] using hp (.inr i) t⟩,
         ⟨fun i t => by simpa [flag] using hq (.inl i) t,
           fun i t => by simpa [flag] using hq (.inr i) t⟩,
         ⟨fun i t => by simpa [flag] using hr (.inl i) t,
           fun i t => by simpa [flag] using hr (.inr i) t⟩⟩

end
end WeilF1.LogarithmicMoments.Table
