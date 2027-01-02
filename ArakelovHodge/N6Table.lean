import ArakelovHodge.N6Data
import ArakelovHodge.FirstReturnExactEven
import ArakelovHodge.FirstReturnExactOdd

namespace WeilF1.LogarithmicMoments.Table
open FirstReturnArithmetic
def sub : List ℤ → List ℤ → List ℤ
  | [], b => b.map (-·)
  | a, [] => a
  | x::a, y::b => (x-y)::sub a b

def total (k : ℕ) : ℤ := if k%2 = 0 then wd * 7 / (10 * (k+1)) else 0
def mid (k : ℕ) : ℤ := total k * 49^(k+1) / 50^(k+1)
def outer (k : ℕ) : ℤ := total k - mid k

def dot (w : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | v::vs, k => (if v = 0 then 0 else v*w k) + dot w vs (k+1)
def bil (w : ℕ → ℤ) (b : List ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | v::vs, k => (if v = 0 then 0 else v*dot w b k) + bil w b vs (k+1)

def entry (i j : ℕ) : ℤ :=
  let p := basis[i]!
  let q := response[j]!
  let r := sub response[i]! project[i]!
  let s := sub q project[j]!
  bil total q p 0 - bil outer charge[j]! p 0 -
    10*(bil mid s r 0 + bil outer (sub s charge[j]!) (sub r charge[i]!) 0)


set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem denominators : 0 < den ∧ 0 < wd := by decide +kernel

def value (i j : ℕ) := (entry i j : ℚ) / (den * den * wd)

theorem lastColumn : ∀ i : Fin 17, value (2*i.val) 32 = Even.exactQ i 16 := by
  decide +kernel

end WeilF1.LogarithmicMoments.Table
