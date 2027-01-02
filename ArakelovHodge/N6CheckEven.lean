import Mathlib.Tactic.FinCases
import ArakelovHodge.N6Table
namespace WeilF1.LogarithmicMoments.Table
open FirstReturnArithmetic
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
private theorem colEven0 : ∀ i : Fin 17, value (2*i.val) 0 = Even.exactQ i 0 := by
  decide +kernel
private theorem colEven1 : ∀ i : Fin 17, value (2*i.val) 2 = Even.exactQ i 1 := by
  decide +kernel
private theorem colEven2 : ∀ i : Fin 17, value (2*i.val) 4 = Even.exactQ i 2 := by
  decide +kernel
private theorem colEven3 : ∀ i : Fin 17, value (2*i.val) 6 = Even.exactQ i 3 := by
  decide +kernel
private theorem colEven4 : ∀ i : Fin 17, value (2*i.val) 8 = Even.exactQ i 4 := by
  decide +kernel
private theorem colEven5 : ∀ i : Fin 17, value (2*i.val) 10 = Even.exactQ i 5 := by
  decide +kernel
private theorem colEven6 : ∀ i : Fin 17, value (2*i.val) 12 = Even.exactQ i 6 := by
  decide +kernel
private theorem colEven7 : ∀ i : Fin 17, value (2*i.val) 14 = Even.exactQ i 7 := by
  decide +kernel
private theorem colEven8 : ∀ i : Fin 17, value (2*i.val) 16 = Even.exactQ i 8 := by
  decide +kernel
private theorem colEven9 : ∀ i : Fin 17, value (2*i.val) 18 = Even.exactQ i 9 := by
  decide +kernel
private theorem colEven10 : ∀ i : Fin 17, value (2*i.val) 20 = Even.exactQ i 10 := by
  decide +kernel
private theorem colEven11 : ∀ i : Fin 17, value (2*i.val) 22 = Even.exactQ i 11 := by
  decide +kernel
private theorem colEven12 : ∀ i : Fin 17, value (2*i.val) 24 = Even.exactQ i 12 := by
  decide +kernel
private theorem colEven13 : ∀ i : Fin 17, value (2*i.val) 26 = Even.exactQ i 13 := by
  decide +kernel
private theorem colEven14 : ∀ i : Fin 17, value (2*i.val) 28 = Even.exactQ i 14 := by
  decide +kernel
private theorem colEven15 : ∀ i : Fin 17, value (2*i.val) 30 = Even.exactQ i 15 := by
  decide +kernel
private theorem colEven16 : ∀ i : Fin 17, value (2*i.val) 32 = Even.exactQ i 16 := by
  decide +kernel
theorem checkEven (i j : Fin 17) : value (2*i.val) (2*j.val) = Even.exactQ i j := by
  fin_cases j
  · exact colEven0 i
  · exact colEven1 i
  · exact colEven2 i
  · exact colEven3 i
  · exact colEven4 i
  · exact colEven5 i
  · exact colEven6 i
  · exact colEven7 i
  · exact colEven8 i
  · exact colEven9 i
  · exact colEven10 i
  · exact colEven11 i
  · exact colEven12 i
  · exact colEven13 i
  · exact colEven14 i
  · exact colEven15 i
  · exact colEven16 i
end WeilF1.LogarithmicMoments.Table
