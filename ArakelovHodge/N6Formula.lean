import ArakelovHodge.N6Table
import ArakelovHodge.LogarithmicMinorant
import ArakelovHodge.FirstReturnKernel
import ArakelovHodge.LogarithmicMoments

/-!
# Exact monomial response

Coefficients are in ascending powers of the centred coordinate. The edge
indicator is applied separately after changing back to physical coordinates.
-/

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
abbrev check (n : ℕ) := combine basis[n]! = response[n]!.map (fun c : ℤ => (c:ℚ))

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
  ring

theorem pot_eval (j : ℕ) (z : ℝ) : atZ (pot j) z = z^j * potential |z| := by
  rw [pot,at_add,at_mon,at_sm,potential,mul_add,Finset.mul_sum]
  congr 1
  · push_cast; ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [at_mon, pow_add, pow_mul |z|, sq_abs, ← pow_mul]
    push_cast
    ring

private theorem power_split (n j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    (∫ s in (-1:ℝ)..1, |z-s|^n * s^j) =
      ∑ l ∈ range (n+1), (n.choose l : ℝ) * (-1)^l *
        ((1-(-1)^n) * z^(n-l+(l+j+1)) +
          ((-1)^n - (-1)^(l+j+1))*z^(n-l)) / ((l:ℝ)+j+1) := by
  let g := fun s : ℝ => (z-s)^n * s^j
  have he (a b : ℝ) : (∫ s in a..b, g s) =
      ∑ l ∈ range (n+1), ((n.choose l : ℝ)*(-1)^l*z^(n-l)) *
        ((b^(l+j+1)-a^(l+j+1))/((l:ℝ)+j+1)) := by
    have hex (s : ℝ) : g s = ∑ l ∈ range (n+1),
        ((n.choose l : ℝ)*(-1)^l*z^(n-l))*s^(l+j) := by
      unfold g
      rw [show z-s = -s+z by ring,add_pow,Finset.sum_mul]
      apply sum_congr rfl
      intro l _
      rw [show -s = -1*s by ring, mul_pow, pow_add]
      ring
    simp_rw [hex]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul,integral_pow,Nat.cast_add]
    · exact fun l _ => (continuous_const.mul (continuous_id.pow (l+j))).intervalIntegrable _ _
  have hc : Continuous (fun s : ℝ => |z-s|^n*s^j) := by fun_prop
  have h₁ : (∫ s in (-1:ℝ)..z, |z-s|^n*s^j) = ∫ s in (-1:ℝ)..z, g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hz.1] at hs
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have h₂ : (∫ s in z..1, |z-s|^n*s^j) = (-1:ℝ)^n * ∫ s in z..1, g s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hz.2] at hs
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hs.1),show -(z-s) = -1*(z-s) by ring,mul_pow]
    unfold g
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) z)
    (hc.intervalIntegrable z 1),h₁,h₂,he,he,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [one_pow, pow_add z (n-l) (l+j+1)]
  ring

theorem conv_eval (j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    atZ (conv j) z = 7/20 * ∫ s in (-1:ℝ)..1,
      FirstReturnKernel.model (7/20 * |z-s|) * s^j := by
  have he (s : ℝ) : FirstReturnKernel.model (7/20 * |z-s|) * s^j =
      ∑ n ∈ range coeff.length, ((coeff[n]! : ℝ)*(7/20)^n) * (|z-s|^n*s^j) := by
    change (∑ n ∈ range coeff.length, (coeff[n]! : ℝ)*(7/20*|z-s|)^n)*s^j = _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro n _
    rw [mul_pow]
    ring
  simp_rw [he]
  have hi (n : ℕ) : Continuous (fun s : ℝ => ((coeff[n]! : ℝ)*(7/20)^n) * (|z-s|^n*s^j)) := by
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hi n).intervalIntegrable _ _),
    Finset.mul_sum,conv,at_sm]
  apply sum_congr rfl
  intro n _
  rw [intervalIntegral.integral_const_mul,power_split n j hz,Finset.mul_sum,Finset.mul_sum,at_sm]
  apply sum_congr rfl
  intro l _
  simp only [term,at_add,at_mon]
  push_cast
  rw [pow_succ (7/20:ℝ) n]
  ring

end
end WeilF1.LogarithmicMoments.Table.Formula
