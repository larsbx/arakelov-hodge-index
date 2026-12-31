import ArakelovHodge.WeilGeometry

/-!
# The exceptional branch in the Connes–Consani composition law

We model the condition in Thm. 7.7 of arXiv:1502.05580v1. The scalar
computed here is the input coefficient on this branch before intersection.
No value is assigned to the germ of the deformed identity.
-/

open Real MeasureTheory Set Filter
open scoped Convolution CompactlySupported Classical

namespace WeilF1.Geometry
noncomputable section

def rationalLog : Set ℝ := {x | ∃ q : ℚ, exp x = (q : ℝ)}

theorem rationalLog_countable : rationalLog.Countable := by
  apply (countable_range (fun q : ℚ => log (q : ℝ))).mono
  rintro x ⟨q, hq⟩
  exact ⟨q, by simp only [← hq, log_exp]⟩

theorem rationalLog_zero : (0 : ℝ) ∈ rationalLog := ⟨1, by simp⟩

theorem rationalLog_neg {x : ℝ} (hx : x ∈ rationalLog) : -x ∈ rationalLog := by
  obtain ⟨q, hq⟩ := hx
  exact ⟨q⁻¹, by rw [exp_neg, hq, Rat.cast_inv]⟩

theorem rationalLog_return (p : Nat.Primes) (m : ℕ) :
    ((m : ℝ) + 1) * log (p : ℕ) ∈ rationalLog := by
  refine ⟨((p : ℕ) : ℚ) ^ (m + 1), ?_⟩
  have hp : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  rw [← Nat.cast_add_one, exp_nat_mul, exp_log hp, Rat.cast_pow, Rat.cast_natCast]

/-- For fixed output x the factors have scales exp t and exp (x-t).
Their product is rational and both factors are irrational on this branch. -/
def exceptional (x t : ℝ) : Prop :=
  x ∈ rationalLog ∧ t ∉ rationalLog ∧ x - t ∉ rationalLog

theorem exceptional_ae {x : ℝ} (hx : x ∈ rationalLog) :
    ∀ᵐ t : ℝ, exceptional x t := by
  have hc : {t | x - t ∈ rationalLog}.Countable := by
    apply (countable_range (fun q : ℚ => x - log (q : ℝ))).mono
    rintro t ⟨q, hq⟩
    exact ⟨q, by simp only [← hq, log_exp, sub_sub_cancel]⟩
  filter_upwards [rationalLog_countable.ae_notMem volume, hc.ae_notMem volume] with t ht hu
  exact ⟨hx, ht, hu⟩

def tangent (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, if exceptional x t then u t * v (x - t) else 0

theorem tangent_eq (u v : ℝ → ℝ) {x : ℝ} (hx : x ∈ rationalLog) :
    tangent u v x = (u ⋆ v) x := by
  simp only [tangent, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [exceptional_ae hx] with t ht
  exact ite_eq_left ht

theorem tangent_off (u v : ℝ → ℝ) {x : ℝ} (hx : x ∉ rationalLog) :
    tangent u v x = 0 := by simp [tangent, exceptional, hx]

theorem tangent_ae_zero (u v : ℝ → ℝ) : tangent u v =ᵐ[volume] 0 := by
  filter_upwards [rationalLog_countable.ae_notMem volume] with x hx
  exact tangent_off u v hx

/-- Smear after transposition, including its modular factor. -/
def tagged (f g : T) := tangent (weight (f : C_c(ℝ, ℝ))) (adj (weight (g : C_c(ℝ, ℝ))))

theorem tagged_eq (f g : T) {x : ℝ} (hx : x ∈ rationalLog) :
    tagged f g x = product f g x := tangent_eq _ _ hx

theorem tagged_orbit (f g : T) (p : Nat.Primes) :
    orbit p (tagged f g) = orbit p (product f g) := by
  unfold orbit
  congr 1
  apply tsum_congr
  intro m
  have hx := rationalLog_return p m
  rw [adj, adj, tagged_eq f g hx, tagged_eq f g (rationalLog_neg hx)]


def corr (f g : T) := ⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)

/-- Ordinary branch expressed in centred coordinates. -/
def bulk (f g : T) (x : ℝ) := exp (x / 2) * (product f g x - tagged f g x)

theorem bulk_off (f g : T) {x : ℝ} (hx : x ∉ rationalLog) :
    bulk f g x = corr f g x := by
  unfold bulk tagged
  rw [tangent_off _ _ hx, sub_zero, product, weight_conv, weight, ← mul_assoc, ← exp_add,
    show x / 2 + -x / 2 = 0 by ring, exp_zero, one_mul]
  rfl

theorem bulk_on (f g : T) {x : ℝ} (hx : x ∈ rationalLog) : bulk f g x = 0 := by
  rw [bulk, tagged_eq f g hx, sub_self, mul_zero]

theorem tagged_zero (f g : T) : tagged f g 0 = corr f g 0 := by
  rw [tagged_eq f g rationalLog_zero, product, weight_conv]
  simp [weight, corr]

end
end WeilF1.Geometry
