import ArakelovHodge.OrbitRestriction

/-!
# N6. Intersection by a fundamental-domain calculation

Integrate two lifted kernels over one source period and one target period,
summing over lifts of the target. The second source is displaced by a deck
transformation. At infinity use the two real normal maps and the finite
contact normalization from the real Gamma factor.
-/

open Real MeasureTheory Filter Set Topology
open WeilF1.Geometry.Germ
namespace WeilF1.Geometry.Plane
noncomputable section

/-- Integral over the target circle, keeping the common lift in each product.
The coordinate z measures displacement from the source. -/
def sheets (p : Nat.Primes) (b s x : ℝ) (F G : Band) : ℝ :=
  ∑' k : AddSubgroup.zmultiples (log (p : ℕ)),
    ∫ z in Ioc b (b + log (p : ℕ)),
      F.val s (s + (k.val + z)) * G.val (s+x) (s + (k.val + z))

/-- A compact transverse support meets only finitely many target sheets.
This also rules out the default value of a nonsummable total sum. -/
theorem sheets_summable (p : Nat.Primes) (b s x : ℝ) (F G : Band) :
    Summable (fun k : AddSubgroup.zmultiples (log (p : ℕ)) =>
      ∫ z in Ioc b (b + log (p : ℕ)),
        F.val s (s + (k.val + z)) * G.val (s+x) (s + (k.val + z))) := by
  classical
  obtain ⟨R, hR⟩ := exists_bound (compact F)
  let L := log (p : ℕ)
  have hc : IsClosed (AddSubgroup.zmultiples L : Set ℝ) :=
    AddSubgroup.isClosed_of_discreteTopology
  letI : DiscreteTopology ↥(AddSubgroup.zmultiples L : Set ℝ) :=
    NormedSpace.discreteTopology_zmultiples L
  have hf := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_Icc (a := -R-b-L) (b := R-b))).finite_of_discrete
  refine summable_of_ne_finset_zero (s := hf.toFinset) ?_
  intro k hk
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  change F.val s (s + (k.val + z)) * G.val (s+x) (s + (k.val + z)) = 0
  rw [entry, add_sub_cancel_left]
  apply mul_eq_zero_of_left
  apply hR
  by_contra! hn
  obtain ⟨hl, hu⟩ := abs_le.mp hn
  have hz' : z ≤ b + L := hz.2
  apply hk
  apply hf.mem_toFinset.mpr
  change -R-b-L ≤ k.val ∧ k.val ≤ R-b
  constructor <;> linarith [hz.1]

theorem sheets_unfold (p : Nat.Primes) (b s x : ℝ) (F G : Band) :
    sheets p b s x F G = convolution F G x := by
  rw [← overlap_eq F G 0 x, overlap, zero_add]
  rw [(isAddFundamentalDomain_Ioc (period_pos p) b volume).integral_eq_tsum''
    _ (overlap_integrable F G x)]
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z _
  change F.val s (s + (k.val + z)) * G.val (s+x) (s + (k.val + z)) =
    F.val 0 (k.val + z) * G.val x (k.val + z)
  rw [invariant G s x, ← invariant F s 0, add_zero]

/-- The two origins of the integration domains can be chosen independently. -/
def sheetMass (p : Nat.Primes) (a b x : ℝ) (F G : Band) : ℝ :=
  ∫ s in Ioc a (a + log (p : ℕ)), sheets p b s x F G

theorem sheetMass_eq (p : Nat.Primes) (a b x : ℝ) (F G : Band) :
    sheetMass p a b x F G = log (p : ℕ) * convolution F G x := by
  simp only [sheetMass, sheets_unfold, setIntegral_const, smul_eq_mul,
    volume_real_Ioc_of_le (le_add_of_nonneg_right (period_pos p).le), add_sub_cancel_left]

theorem sheetMass_restriction (p : Nat.Primes) (a b x : ℝ) (F G : Band) :
    sheetMass p a b x F G + sheetMass p a b (-x) F G =
      log (p : ℕ) * Germ.Orbit.degree p (restrict p a x (compose F G)) := by
  rw [sheetMass_eq, sheetMass_eq, degree_restrict, compose, row_smear, mul_add]
  rfl

def returnTerm (p : Nat.Primes) (a b : ℝ) (F G : Band) (j : ℕ) :=
  exp (-shift p j / 2) *
    (sheetMass p a b (shift p j) F G + sheetMass p a b (-shift p j) F G)

/-- Sum over all nonidentity deck transformations, paired with their inverses. -/
def periodic (p : Nat.Primes) (a b : ℝ) (F G : Band) :=
  ∑' j : ℕ, returnTerm p a b F G j

theorem returnTerm_eq (p : Nat.Primes) (a b : ℝ) (F G : Band) (j : ℕ) :
    returnTerm p a b F G j = log (p : ℕ) * naTerm p (composed F G).val j := by
  rw [returnTerm, sheetMass_restriction, degree_restrict, compose, row_smear]
  simp only [shift, naTerm, neg_mul]
  ring

theorem returns_summable (p : Nat.Primes) (a b : ℝ) (F G : Band) :
    Summable (returnTerm p a b F G) := by
  obtain ⟨R, hR⟩ := exists_bound (composed F G).property.2
  exact ((naTerm_summable p.prop.one_lt hR).mul_left (log (p : ℕ))).congr
    (fun j => (returnTerm_eq p a b F G j).symm)

theorem periodic_eq (p : Nat.Primes) (a b : ℝ) (F G : Band) :
    periodic p a b F G = returns (classOf (composed F G)) p := by
  rw [returns_class, weilNonArchimedean_eq, ← tsum_mul_left]
  exact tsum_congr (returnTerm_eq p a b F G)

theorem periodic_summable (a b : ℝ) (F G : Band) :
    Summable (fun p : Nat.Primes => periodic p a b F G) := by
  obtain ⟨R, hR⟩ := exists_bound (composed F G).property.2
  simp only [periodic_eq, returns_class]
  exact primes_summable hR

/-- Normal displacement between the diagonal and the graph of dilation c. -/
def normal (c y : ℝ) := y - c*y

theorem normal_deriv (c : ℝ) : deriv (normal c) 0 = 1 - c := by
  exact ((hasDerivAt_id' (0 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).const_mul c)).deriv.trans
    (by rw [mul_one])

def density (x : ℝ) := exp (x/2) / 2 *
  (1 / |deriv (normal (exp x)) 0| + 1 / |deriv (normal (-exp x)) 0|)

theorem density_eq (x : ℝ) : density x = jacobian x := by
  rw [density, normal_deriv, normal_deriv, sub_neg_eq_add, jacobian]

/-- The incidence calculation uses no comparison kernel or quotient trace. -/
def truncate (a b t : ℝ) (F G : Band) : ℝ :=
  calibration * overlap F G a 0 +
    ((∫ x in Ioi (log (1+t)), (overlap F G a x + overlap F G a (-x)) * density x) +
      overlap F G a 0 * log (t / (2+t))) +
    ∑' p : Nat.Primes, periodic p a b F G

theorem truncate_eq (a b t : ℝ) (F G : Band) :
    truncate a b t F G = traceAt calibration (classOf (composed F G)) t := by
  simp only [truncate, traceAt, periodic_eq, overlap_eq, density_eq, identity_class,
    profile_class, folded, displacement]
  rfl

def intersection (F G : Band) :=
  limUnder (𝓝[>] 0) (fun t => truncate 0 0 t F G)

theorem intersection_limit (a b : ℝ) (F G : Band) :
    Tendsto (fun t => truncate a b t F G) (𝓝[>] 0) (𝓝 (K (composed F G).val)) := by
  simp only [truncate_eq]
  simpa only [sub_self, zero_mul, add_zero] using trace_limit calibration (composed F G)

theorem intersection_eq (F G : Band) : intersection F G = K (convolution F G) :=
  (intersection_limit 0 0 F G).limUnder_eq

end
end WeilF1.Geometry.Plane
