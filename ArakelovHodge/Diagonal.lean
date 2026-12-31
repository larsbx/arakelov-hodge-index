import ArakelovHodge.Regularized
import ArakelovHodge.Tangential

/-!
# N6. A regularized evaluation and its descent problem

The bulk integral can ignore all rational outputs. The contact coefficient
and the orbit sums come from the exceptional branch. This is a proposed
evaluation of coefficients, with a separate comparison required on classes.
-/

open Real MeasureTheory Filter Set Topology
open scoped CompactlySupported Convolution ContDiff

namespace WeilF1.Geometry
noncomputable section

theorem cutoff_bulk (f g : T) (c : ℝ) : cutoff (bulk f g) c = cutoff (corr f g) c := by
  funext ε
  have ha : raw (bulk f g) =ᵐ[volume] raw (corr f g) := by
    filter_upwards [rationalLog_countable.ae_notMem volume] with x hx
    have hn : -x ∉ rationalLog := fun h => hx (by simpa using rationalLog_neg h)
    rw [raw, raw, bulk_off f g hx, bulk_off f g hn]
  unfold cutoff
  rw [integral_congr_ae (ae_restrict_of_ae (s := Ioi ε) ha)]

/-- Only the real-place integral is cut off. -/
def diagonalCut (f g : T) (ε : ℝ) : ℝ :=
  cutoff (bulk f g) (tagged f g 0) ε + ∑' p : Nat.Primes, orbit p (tagged f g)

theorem diagonal_limit (f g : T) :
    Tendsto (diagonalCut f g) (𝓝[>] 0) (𝓝 (B f g)) := by
  have ht : Tendsto (cutoff (corr f g) (corr f g 0)) (𝓝[>] 0)
      (𝓝 (weilArchimedean (corr f g))) :=
    cutoff_limit (conv_contDiff f g) (conv_hasCompactSupport f g)
  simp only [diagonalCut, cutoff_bulk, tagged_zero, tagged_orbit, product, weight_conv,
    orbit_weight, B, K]
  exact ht.add_const _

end
end WeilF1.Geometry
