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
  unfold diagonalCut
  simp only [cutoff_bulk, tagged_zero, tagged_orbit, product, weight_conv,
    orbit_weight, B, K]
  exact ht.add_const (∑' p : Nat.Primes, weilNonArchimedean p (corr f g))

/-- The evaluation is defined on a larger domain than the mixed products. -/
abbrev Coeff := {h : ℝ → ℝ // ContDiff ℝ 1 h ∧ HasCompactSupport h}

def evalCoeff (h : Coeff) := K h.val

theorem evalCoeff_limit (h : Coeff) :
    Tendsto (fun ε => cutoff h.val (h.val 0) ε +
      ∑' p : Nat.Primes, orbit p (weight h.val)) (𝓝[>] 0) (𝓝 (evalCoeff h)) := by
  simp only [orbit_weight]
  exact (cutoff_limit h.property.1 h.property.2).add_const _

variable {S : Surface} (G : Graphs S)

def coeffClass (h : Coeff) := G.Z (weight h.val)

/-- This tests the proposed class equivalence independently of the pairing. -/
def Descends : Prop := Function.FactorsThrough evalCoeff (coeffClass G)

/-- Zero off the specified image is arbitrary. No linear extension is asserted. -/
def evaluation : S.Cl → ℝ := Function.extend (coeffClass G) evalCoeff (fun _ => 0)

theorem descends_iff : Descends G ↔
    ∃ D : S.Cl → ℝ, ∀ h : Coeff, D (coeffClass G h) = evalCoeff h := by
  constructor
  · intro hd
    exact ⟨evaluation G, Function.FactorsThrough.extend_apply hd _⟩
  · rintro ⟨D, hD⟩ a b hab
    rw [← hD a, ← hD b, hab]

def regularize : Graphs S := { G with diagonal := evaluation G }

theorem evaluation_product (hd : Descends G) (f g : T) :
    evaluation G (G.Z (product f g)) = B f g := by
  let h : Coeff := ⟨corr f g, conv_contDiff f g, conv_hasCompactSupport f g⟩
  rw [product, weight_conv]
  exact Function.FactorsThrough.extend_apply hd (fun _ => 0) h

/-- Independent geometric obligation. Compare the actual intersection to the
cutoff, including the exceptional channels, for all mixed pairs. -/
def CutoffComparison : Prop :=
  ∀ f g, Tendsto (diagonalCut f g) (𝓝[>] 0) (𝓝 (S.pair (G.cls f) (G.cls g)))

theorem regularized_intersections (hd : Descends G) (hc : CutoffComparison G) :
    Intersections (regularize G) where
  compose f g := (tendsto_nhds_unique (hc f g) (diagonal_limit f g)).trans
    (evaluation_product G hd f g).symm
  localTerms f g := by
    change evaluation G (G.Z (product f g)) = _
    rw [evaluation_product G hd, product, weight_conv, infinity_weight]
    simp only [orbit_weight, B, K]

end
end WeilF1.Geometry
