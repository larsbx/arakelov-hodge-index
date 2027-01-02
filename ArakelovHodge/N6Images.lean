import ArakelovHodge.N6Formula
import Mathlib.Tactic.FinCases

namespace WeilF1.LogarithmicMoments.Table.Formula
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
private theorem image0 : check 0 := by decide +kernel
private theorem image2 : check 2 := by decide +kernel
private theorem image4 : check 4 := by decide +kernel
private theorem image6 : check 6 := by decide +kernel
private theorem image8 : check 8 := by decide +kernel
private theorem image10 : check 10 := by decide +kernel
private theorem image12 : check 12 := by decide +kernel
private theorem image14 : check 14 := by decide +kernel
private theorem image16 : check 16 := by decide +kernel
private theorem image18 : check 18 := by decide +kernel
private theorem image20 : check 20 := by decide +kernel
private theorem image22 : check 22 := by decide +kernel
private theorem image24 : check 24 := by decide +kernel
private theorem image26 : check 26 := by decide +kernel
private theorem image28 : check 28 := by decide +kernel
private theorem image30 : check 30 := by decide +kernel
private theorem image32 : check 32 := by decide +kernel
private theorem image1 : check 1 := by decide +kernel
private theorem image3 : check 3 := by decide +kernel
private theorem image5 : check 5 := by decide +kernel
private theorem image7 : check 7 := by decide +kernel
private theorem image9 : check 9 := by decide +kernel
private theorem image11 : check 11 := by decide +kernel
private theorem image13 : check 13 := by decide +kernel
private theorem image15 : check 15 := by decide +kernel
private theorem image17 : check 17 := by decide +kernel
private theorem image19 : check 19 := by decide +kernel
private theorem image21 : check 21 := by decide +kernel
private theorem image23 : check 23 := by decide +kernel
private theorem image25 : check 25 := by decide +kernel
private theorem image27 : check 27 := by decide +kernel
private theorem image29 : check 29 := by decide +kernel
private theorem image31 : check 31 := by decide +kernel

theorem all_images (n : Fin 33) : check n.val := by
  fin_cases n
  · exact image0
  · exact image1
  · exact image2
  · exact image3
  · exact image4
  · exact image5
  · exact image6
  · exact image7
  · exact image8
  · exact image9
  · exact image10
  · exact image11
  · exact image12
  · exact image13
  · exact image14
  · exact image15
  · exact image16
  · exact image17
  · exact image18
  · exact image19
  · exact image20
  · exact image21
  · exact image22
  · exact image23
  · exact image24
  · exact image25
  · exact image26
  · exact image27
  · exact image28
  · exact image29
  · exact image30
  · exact image31
  · exact image32

end WeilF1.LogarithmicMoments.Table.Formula
