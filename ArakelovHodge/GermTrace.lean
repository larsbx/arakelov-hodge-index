import ArakelovHodge.GermDescent
import ArakelovHodge.RealCalibration

/-!
# N6. A calibrated trace on local divisor classes

No kernel appears in the definition. Read the identity and the returns
from the tropical bends, use their continuous interpolation for the real
fixed-point term, and use the real Gamma factor to fix the finite part.
-/

open Real Filter Set Topology MeasureTheory
namespace WeilF1.Geometry.Germ
noncomputable section

/-- The continuous extension of the contact data. -/
def profile : LocalDivisors → ℝ → ℝ :=
  Quotient.lift folded (fun h k he => (equivalent_iff h k).mp he)

theorem profile_class (h : Coeff) : profile (classOf h) = folded h := rfl

def mark (D : LocalDivisors) (n m : ℕ) := profile D (ratio n m)

theorem mark_order (h : Coeff) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    mark (classOf h) n m = order (chart h n m) := (chart_order h hn hm).value.symm

theorem profile_unique (h : Coeff) {u : ℝ → ℝ} (hu : Continuous u)
    (hm : ∀ n m : ℕ, 0 < n → 0 < m → u (ratio n m) = order (chart h n m)) :
    u = profile (classOf h) := by
  have e : EqOn u (folded h) ratios := by
    rintro _ ⟨n, m, hn, hp, rfl⟩
    exact (hm n m hn hp).trans (chart_order h hn hp).value
  funext x
  exact e.closure hu (continuous_folded h) (ratios_dense x)

/-- Zero is fixed by reflection and was counted twice in the folded profile. -/
def identityMass (D : LocalDivisors) := mark D 1 1 / 2

theorem identity_class (h : Coeff) : identityMass (classOf h) = h.val 0 := by
  simp [identityMass, mark, profile_class, ratio, folded]

/-- Period length times the half-density weighted contact at each iterate. -/
def returns (D : LocalDivisors) (p : Nat.Primes) :=
  log (p : ℕ) * ∑' j : ℕ,
    exp (-(ratio 1 ((p : ℕ) ^ (j+1))) / 2) * mark D 1 ((p : ℕ) ^ (j+1))

theorem returns_class (h : Coeff) (p : Nat.Primes) :
    returns (classOf h) p = weilNonArchimedean p h.val := by
  rw [returns, weilNonArchimedean_eq]
  refine congrArg (fun z : ℝ => log (p : ℕ) * z) ?_
  apply tsum_congr
  intro j
  have e : ratio 1 ((p : ℕ) ^ (j+1)) = ((j : ℝ)+1) * log (p : ℕ) := by
    simp [ratio, log_pow]
  simp only [mark, profile_class, e, folded, naTerm, neg_mul]

/-- Here t is the positive perturbation of the left action. The coefficient
κ of the finite contact is left free to test uniqueness. -/
def traceAt (κ : ℝ) (D : LocalDivisors) (t : ℝ) : ℝ :=
  κ * identityMass D +
    ((∫ x in Ioi (displacement t), profile D x * jacobian x) +
      identityMass D * log (t / (2+t))) + ∑' p : Nat.Primes, returns D p

theorem traceAt_eq (κ : ℝ) (h : Coeff) {t : ℝ} (ht : 0 < t) :
    traceAt κ (classOf h) t =
      (cutoff h.val (h.val 0) (displacement t) +
        ∑' p : Nat.Primes, orbit p (weight h.val)) + (κ - calibration) * h.val 0 := by
  have hi : (∫ x in Ioi (displacement t), profile (classOf h) x * jacobian x) =
      ∫ x in Ioi (displacement t), raw h.val x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hp : 0 < displacement t := log_pos (lt_add_of_pos_right _ ht)
    change profile (classOf h) x * jacobian x = raw h.val x
    rw [profile_class, jacobian_eq (hp.trans hx), folded, raw, mul_div_assoc]
  rw [traceAt, hi, identity_class, displacement_counter ht, cutoff, calibration_eq]
  simp only [returns_class, orbit_weight]
  ring

theorem trace_limit (κ : ℝ) (h : Coeff) :
    Tendsto (traceAt κ (classOf h)) (𝓝[>] 0)
      (𝓝 (K h.val + (κ - calibration) * h.val 0)) := by
  have hl := ((evalCoeff_limit h).comp displacement_limit).add_const
    ((κ - calibration) * h.val 0)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (traceAt_eq κ h ht).symm

def trace (κ : ℝ) (D : LocalDivisors) := limUnder (𝓝[>] 0) (traceAt κ D)

theorem trace_class (h : Coeff) : trace calibration (classOf h) = K h.val := by
  unfold trace
  rw [(trace_limit calibration h).limUnder_eq, sub_self, zero_mul, add_zero]

def mixed (f g : T) : Coeff := ⟨corr f g, conv_contDiff f g, conv_hasCompactSupport f g⟩

theorem trace_mixed (f g : T) : trace calibration (classOf (mixed f g)) = B f g :=
  trace_class _

theorem identity_tagged (f g : T) :
    identityMass (classOf (mixed f g)) = tagged f g 0 := by
  rw [identity_class, tagged_zero]
  rfl

theorem returns_tagged (f g : T) (p : Nat.Primes) :
    returns (classOf (mixed f g)) p = orbit p (tagged f g) := by
  rw [returns_class, tagged_orbit, product, weight_conv, orbit_weight]
  rfl

variable {S : Surface} (G : Graphs S)

theorem descends (hr : RespectsLocal G) : Descends G := by
  intro h k he
  change K h.val = K k.val
  rw [← trace_class h, ← trace_class k, class_eq G hr he]

/-- Descent does not supply the independent pairing comparison. -/
theorem intersections (hr : RespectsLocal G)
    (hp : ∀ f g, S.pair (G.cls f) (G.cls g) = trace calibration (classOf (mixed f g))) :
    Intersections (regularize G) := by
  apply regularized_intersections G (descends G hr)
  intro f g
  rw [hp, trace_mixed]
  exact diagonal_limit f g

end
end WeilF1.Geometry.Germ
