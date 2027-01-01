import ArakelovHodge

open Real Matrix
open WeilF1 WeilF1.Geometry.Plane

example : (693/1000 : ℝ) < log 2 := by linarith [log_two_gt_d9]
example : log 2 < (694/1000 : ℝ) := by linarith [log_two_lt_d9]
example : (7/10 : ℝ) < log 3 := by linarith [log_three_gt_d9]

example (a : ℝ) (F G : Band) (hf : F ∈ strip a (693/1000))
    (hg : G ∈ strip a (693/1000)) :
    (∑' p : Nat.Primes, weilNonArchimedean p (convolution F G)) = 0 :=
  primeSum_before_two (by linarith [log_two_gt_d9]) fun _ h => mixed_overlap_support hf hg h

example (a : ℝ) (F G : Band) (hf : F ∈ strip a (694/1000))
    (hg : G ∈ strip a (694/1000)) :
    (∑' p : Nat.Primes, weilNonArchimedean p (convolution F G)) =
      ∫ t, row F t * firstResponse G t :=
  primeSum_first_response hf hg (by linarith [log_three_gt_d9])

example : momentGram 0 (1/64) 2 (1 : Fin 2) (1 : Fin 2) = (1 : ℝ)/786432 := by
  rw [momentGram_entry 0 (by norm_num)]
  norm_num
