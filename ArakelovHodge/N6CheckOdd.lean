import Mathlib.Tactic.FinCases
import ArakelovHodge.N6Table
namespace WeilF1.LogarithmicMoments.Table
open FirstReturnArithmetic
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
private theorem colOdd0 : ∀ i : Fin 16, value (2*i.val+1) 1 = Odd.exactQ i 0 := by
  decide +kernel
private theorem colOdd1 : ∀ i : Fin 16, value (2*i.val+1) 3 = Odd.exactQ i 1 := by
  decide +kernel
private theorem colOdd2 : ∀ i : Fin 16, value (2*i.val+1) 5 = Odd.exactQ i 2 := by
  decide +kernel
private theorem colOdd3 : ∀ i : Fin 16, value (2*i.val+1) 7 = Odd.exactQ i 3 := by
  decide +kernel
private theorem colOdd4 : ∀ i : Fin 16, value (2*i.val+1) 9 = Odd.exactQ i 4 := by
  decide +kernel
private theorem colOdd5 : ∀ i : Fin 16, value (2*i.val+1) 11 = Odd.exactQ i 5 := by
  decide +kernel
private theorem colOdd6 : ∀ i : Fin 16, value (2*i.val+1) 13 = Odd.exactQ i 6 := by
  decide +kernel
private theorem colOdd7 : ∀ i : Fin 16, value (2*i.val+1) 15 = Odd.exactQ i 7 := by
  decide +kernel
private theorem colOdd8 : ∀ i : Fin 16, value (2*i.val+1) 17 = Odd.exactQ i 8 := by
  decide +kernel
private theorem colOdd9 : ∀ i : Fin 16, value (2*i.val+1) 19 = Odd.exactQ i 9 := by
  decide +kernel
private theorem colOdd10 : ∀ i : Fin 16, value (2*i.val+1) 21 = Odd.exactQ i 10 := by
  decide +kernel
private theorem colOdd11 : ∀ i : Fin 16, value (2*i.val+1) 23 = Odd.exactQ i 11 := by
  decide +kernel
private theorem colOdd12 : ∀ i : Fin 16, value (2*i.val+1) 25 = Odd.exactQ i 12 := by
  decide +kernel
private theorem colOdd13 : ∀ i : Fin 16, value (2*i.val+1) 27 = Odd.exactQ i 13 := by
  decide +kernel
private theorem colOdd14 : ∀ i : Fin 16, value (2*i.val+1) 29 = Odd.exactQ i 14 := by
  decide +kernel
private theorem colOdd15 : ∀ i : Fin 16, value (2*i.val+1) 31 = Odd.exactQ i 15 := by
  decide +kernel
theorem checkOdd (i j : Fin 16) : value (2*i.val+1) (2*j.val+1) = Odd.exactQ i j := by
  fin_cases j
  · exact colOdd0 i
  · exact colOdd1 i
  · exact colOdd2 i
  · exact colOdd3 i
  · exact colOdd4 i
  · exact colOdd5 i
  · exact colOdd6 i
  · exact colOdd7 i
  · exact colOdd8 i
  · exact colOdd9 i
  · exact colOdd10 i
  · exact colOdd11 i
  · exact colOdd12 i
  · exact colOdd13 i
  · exact colOdd14 i
  · exact colOdd15 i
end WeilF1.LogarithmicMoments.Table
