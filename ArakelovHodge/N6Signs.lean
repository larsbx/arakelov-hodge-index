import ArakelovHodge.N6Blocks
import ArakelovHodge.N6Expansion
import ArakelovHodge.N6Images
import ArakelovHodge.N6Legendre
import ArakelovHodge.N6Span
import ArakelovHodge.N6Parity

namespace WeilF1.LogarithmicMoments.Table
open Geometry.Plane

theorem column_checks (i : Modes) : Formula.check (deg i) :=
  Formula.all_images ⟨deg i,deg_lt i⟩

/-- No moment conditions are imposed on the input row. -/
theorem widest (F : Band) (hf : F ∈ strip 0 width) : 0 ≤ defect F := by
  have hc : ContDiff ℝ 1 (row F) := smooth F
  obtain ⟨x,hm⟩ := cover (row F) hc.continuous
  have hu : ContDiff ℝ 1 (row F - mix x p) := hc.sub (smooth_mix x)
  obtain ⟨L,_,hL⟩ := Operator.lip hu
  obtain ⟨hp,hq,hr⟩ := all_parity
  exact projected_defect (u := row F - mix x p) (L := L) hf hp hq hr (low_symm column_checks)
    (fun i j => (low_entry i j).1) (fun i j => (residual_entry i j).1)
    blocks.1 blocks.2 x hu.continuous hL hm (mix_sq x) (mix_int hu.continuous x)
    (projected_expansion column_checks x hc hm)

theorem strip_sign {a b : ℝ} (hb : b ≤ 7/10) {F : Band} (hf : F ∈ strip a b) :
    0 ≤ defect F :=
  full_strip_transport widest a hb F hf

theorem four_signs (a : ℝ) :
    (∀ F ∈ strip a (69/100), 0 ≤ defect F) ∧
    (∀ F ∈ strip a (693/1000), 0 ≤ defect F) ∧
    (∀ F ∈ strip a (694/1000), 0 ≤ defect F) ∧
    (∀ F ∈ strip a (7/10), 0 ≤ defect F) :=
  ⟨fun _ hf => strip_sign (b := 69/100) (by norm_num) hf,
    fun _ hf => strip_sign (b := 693/1000) (by norm_num) hf,
    fun _ hf => strip_sign (b := 694/1000) (by norm_num) hf,
    fun _ hf => strip_sign (b := 7/10) le_rfl hf⟩

end WeilF1.LogarithmicMoments.Table
