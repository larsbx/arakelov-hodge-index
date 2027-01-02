import ArakelovHodge.N6Table
import ArakelovHodge.LogarithmicMinorant
import ArakelovHodge.FirstReturnKernel
import ArakelovHodge.LogarithmicMoments

open Finset
namespace WeilF1.LogarithmicMoments.Table.Formula

abbrev L := List ℚ

def add : L → L → L
  | [], b => b
  | a, [] => a
  | x::a,y::b => (x+y)::add a b

def mon : ℕ → ℚ → L
  | 0, a => [a]
  | n+1, a => 0::mon n a

def sm (f : ℕ → L) : ℕ → L
  | 0 => []
  | n+1 => add (sm f n) (f n)

def scale (c : ℚ) (p : L) := p.map (c*·)

def coeff : L := [7/4, 1/48, 9/32, -7/11520, 1/512, 31/1935360, 23/61440,
  -127/309657600, -153/4587520, 73/7007109120, 16843/4954521600]

def singular (j : ℕ) := sm (fun k =>
  add (mon j (1/(k+1)))
    (mon (j-1-k) (-(((-1:ℚ)^(k+1)+1)/(2*(k+1))))) ) j

def pot (j : ℕ) := add (mon j (-13655/10000))
  (sm (fun k => mon (j+2*(k+1)) (1/(2*(k+1)))) 12)

def term (j n l : ℕ) :=
  let m := l+j+1
  let v : ℚ := (7/20)^(n+1) * coeff[n]! * n.choose l * (-1)^l / m
  add (mon (n-l+m) (v * (1-(-1)^n))) (mon (n-l) (v * ((-1)^n - (-1)^m)))

def conv (j : ℕ) := sm (fun n => sm (term j n) (n+1)) coeff.length
def image (j : ℕ) := add (add (singular j) (pot j)) (conv j)
def combine (a : List ℤ) := sm (fun j => if a[j]! = 0 then [] else
    scale (a[j]! : ℚ) (image j)) a.length
abbrev check (n : ℕ) := combine basis[n]! = response[n]!.map (fun c => (c:ℚ))

noncomputable section
def atZ : L → ℝ → ℝ
  | [], _ => 0
  | c::p,z => c + z * atZ p z

theorem at_add (a b : L) (z : ℝ) : atZ (add a b) z = atZ a z + atZ b z := by
  induction a generalizing b with
  | nil => simp [add,atZ]
  | cons c cs ih =>
    cases b with
    | nil => simp [add,atZ]
    | cons d ds =>
      rw [add,atZ,atZ,atZ,ih,Rat.cast_add]
      ring

theorem at_mon (n : ℕ) (v : ℚ) (z : ℝ) : atZ (mon n v) z = v*z^n := by
  induction n with
  | zero => simp [mon,atZ]
  | succ n ih => rw [mon,atZ,ih,pow_succ,Rat.cast_zero]; ring

theorem at_scale (c : ℚ) (p : L) (z : ℝ) : atZ (scale c p) z = c * atZ p z := by
  unfold scale
  induction p with
  | nil => simp [atZ]
  | cons d ds ih => rw [List.map_cons,atZ,atZ,ih,Rat.cast_mul]; ring

theorem at_sm (f : ℕ → L) (n : ℕ) (z : ℝ) :
    atZ (sm f n) z = ∑ i ∈ range n, atZ (f i) z := by
  induction n with
  | zero => simp [sm,atZ]
  | succ n ih => rw [sm,at_add,ih,sum_range_succ]

theorem singular_eval (j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    atZ (singular j) z = (∫ s in (-1:ℝ)..1, (z^j-s^j)/|z-s|) / 2 := by
  rw [singular, at_sm, monomial_response j hz.1 hz.2, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [at_add, at_mon, at_mon,
    show z^j = z^(j-1-k)*z^(k+1) by
      rw [← pow_add,show j-1-k+(k+1)=j by have := mem_range.mp hk; omega]]
  push_cast
  rw [one_pow]
  field_simp
  <;> ring

theorem pot_eval (j : ℕ) (z : ℝ) : atZ (pot j) z = z^j * potential |z| := by
  rw [pot,at_add,at_mon,at_sm,potential,mul_add,Finset.mul_sum]
  congr 1
  · push_cast; ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [at_mon, pow_add, pow_mul |z|, sq_abs, ← pow_mul]
    push_cast
    ring

end
end WeilF1.LogarithmicMoments.Table.Formula

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem WeilF1.LogarithmicMoments.Table.Formula.sample :
    WeilF1.LogarithmicMoments.Table.Formula.check 32 := by decide +kernel
