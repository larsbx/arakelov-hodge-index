import ArakelovHodge.N6Signs
import ArakelovHodge.FirstReturnDefect
import ArakelovHodge.FirstReturnCertificate

open Real Matrix MeasureTheory Polynomial Set
open WeilF1.Geometry.Plane

-- The mixed response covers the whole strip below and above the first return.
example (a : ℝ) {F G : Band} (hf : F ∈ strip a (693/1000))
    (hg : G ∈ strip a (693/1000)) :
    interaction F G = ∫ t, row F t * fullResponse G t :=
  fullResponse_rep hf hg (by linarith [log_three_gt_d9])

example (a : ℝ) {F G : Band} (hf : F ∈ strip a (694/1000))
    (hg : G ∈ strip a (694/1000)) :
    interaction F G = ∫ t, row F t * fullResponse G t :=
  fullResponse_rep hf hg (by linarith [log_three_gt_d9])

-- Coverage is for every coordinate, including when the cutoff exceeds two.
example (a : ℝ) (c : Cut (7/10)) (y : Fin c.size → ℝ) :
    momentsMap c.size (combination (momentLifts a c.pos c.size) y) = y := by
  rw [combination_momentLifts, normalizedPackets_moments]

-- Exact tail formula at the first-return control width.
example (a t : ℝ) {G : Band} (hg : G ∈ strip a (7/10))
    (ht : t ∈ Icc a (a+(7/10))) :
    archResponse G t =
      (log (4 * π) + eulerMascheroniConstant +
        log (1 - exp (-(7/10))) - log (1 + exp (-(7/10)))) * row G t +
        ∫ x in (0 : ℝ)..(7/10), archColumn G t x := by
  rw [archResponse_bounded (by norm_num) hg ht]
  ring

-- An origin certificate for 7/10 has exactly these four transport endpoints.
example (h : ∀ F ∈ strip 0 (7/10), 0 ≤ defect F) (a : ℝ) (F : Band) :
    (F ∈ strip a (69/100) → 0 ≤ defect F) ∧
    (F ∈ strip a (693/1000) → 0 ≤ defect F) ∧
    (F ∈ strip a (694/1000) → 0 ≤ defect F) ∧
    (F ∈ strip a (7/10) → 0 ≤ defect F) :=
  ⟨full_strip_transport h a (by norm_num) F,
    full_strip_transport h a (by norm_num) F,
    full_strip_transport h a (by norm_num) F,
    full_strip_transport h a le_rfl F⟩

-- The first return is strictly between the two closest test widths.
example : (69/100 : ℝ) < log 2 ∧ (693/1000 : ℝ) < log 2 ∧
    log 2 < (694/1000 : ℝ) ∧ log 2 < (7/10 : ℝ) := by
  exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_gt_d9],
    by linarith only [log_two_lt_d9], by linarith only [log_two_lt_d9]⟩

-- No sign hypothesis is supplied here. These four checks require vanishing moments.
example (a : ℝ) (F : Band) (hm : ∀ k < 33, (∫ t, row F t * (t-a)^k) = 0) :
    (F ∈ strip a (69/100) → 0 ≤ defect F) ∧
    (F ∈ strip a (693/1000) → 0 ≤ defect F) ∧
    (F ∈ strip a (694/1000) → 0 ≤ defect F) ∧
    (F ∈ strip a (7/10) → 0 ≤ defect F) :=
  ⟨fun hf => high_strip_sign (by norm_num [WeilF1.LogarithmicMoments.width]) hf hm,
   fun hf => high_strip_sign (by norm_num [WeilF1.LogarithmicMoments.width]) hf hm,
   fun hf => high_strip_sign (by norm_num [WeilF1.LogarithmicMoments.width]) hf hm,
   fun hf => high_strip_sign le_rfl hf hm⟩

-- Arbitrary rows on translated strips, with no supplied sign or moment data.
example (a : ℝ) (F : Band) :
    (F ∈ strip a (69/100) → 0 ≤ defect F) ∧
    (F ∈ strip a (693/1000) → 0 ≤ defect F) ∧
    (F ∈ strip a (694/1000) → 0 ≤ defect F) ∧
    (F ∈ strip a (7/10) → 0 ≤ defect F) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := WeilF1.LogarithmicMoments.Table.four_signs a
  exact ⟨h₁ F,h₂ F,h₃ F,h₄ F⟩
