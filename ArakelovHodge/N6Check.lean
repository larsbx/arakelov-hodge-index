import ArakelovHodge.N6Table
namespace WeilF1.LogarithmicMoments.Table
open FirstReturnArithmetic
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem lastColumn : ∀ i : Fin 17, value (2*i.val) 32 = Even.exactQ i 16 := by
  decide +kernel

end WeilF1.LogarithmicMoments.Table