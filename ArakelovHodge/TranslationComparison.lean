import ArakelovHodge.TranslationSurface

/-!
# N6. Surface restriction and mixed intersection comparison

All laws on smooth bands are independent of the linear retraction used
to totalize the graph map on rough coefficients. The two ruling degrees
use the input itself on the entire continuous compactly supported domain.
-/

open Real MeasureTheory Filter Topology
open scoped CompactlySupported Convolution ContDiff
open WeilF1.Geometry.Germ
namespace WeilF1.Geometry.Plane
noncomputable section

structure Extension where
  lift : (ℝ → ℝ) →ₗ[ℝ] Band
  retract : ∀ F : Band, lift (row F) = F

def extension : Extension where
  lift := row.leftInverse
  retract := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr row_injective)

def center (u : ℝ → ℝ) (x : ℝ) := exp (x/2) * u x

theorem center_weight (f : ℝ → ℝ) : center (weight f) = f := by
  funext x
  rw [center, weight, ← mul_assoc, ← exp_add, show x/2 + -x/2 = 0 by ring, exp_zero, one_mul]

def assign (E : Extension) (u : ℝ → ℝ) : Classes :=
  (E.lift (center u), ∫ x, u x * exp x, ∫ x, u x)

theorem assign_eq (E : Extension) (h : Coeff) :
    assign E (weight h.val) = graph (smear h) := by
  have he : E.lift h.val = smear h := by
    simpa only [row_smear] using E.retract (smear h)
  have hf : forward (smear h) = ∫ x, weight h.val x * exp x := by
    change (∫ x, row (smear h) x * (exp (-x/2) * exp x)) = _
    rw [row_smear]
    congr 1
    funext x
    unfold weight
    ring
  have hb : backward (smear h) = ∫ x, weight h.val x := by
    change (∫ x, row (smear h) x * exp (-x/2)) = _
    rw [row_smear]
    congr 1
    funext x
    exact mul_comm _ _
  rw [assign, center_weight, he, graph, hf, hb]

def coefficient (X : Classes) : Coeff := ⟨row X.1, smooth _, compact _⟩

/-- Restriction of the interior band. The boundary rulings have empty
interior and are recorded separately by the two degree maps. -/
def fibre (p : Nat.Primes) (a x : ℝ) : Classes →ₗ[ℝ] Germ.Orbit.Divisors p :=
  (restrict p a x).comp (LinearMap.fst ℝ Band (ℝ × ℝ))

def pullback (p : Nat.Primes) (a : ℝ) (X : Classes) : Germ.Orbit.Slices p where
  coeff := coefficient X
  cycle n m := fibre p a (ratio n m) X
  restricts n m hn hm := by
    rw [(chart_order _ hn hm).value]
    exact degree_restrict p a _ X.1

private theorem slices_ext {p : Nat.Primes} {d e : Germ.Orbit.Slices p}
    (hc : d.coeff = e.coeff) (he : d.cycle = e.cycle) : d = e := by
  cases d
  cases e
  simp only at hc he
  subst_vars
  rfl

theorem pullback_graph (p : Nat.Primes) (a : ℝ) (h : Coeff) :
    pullback p a (graph (smear h)) = slices p a h := by
  have he : coefficient (graph (smear h)) = h := Subtype.ext (row_smear h)
  exact slices_ext he rfl

def evaluate (p : Nat.Primes) (a : ℝ) (X : Classes) :=
  Germ.Orbit.diagonal calibration (Quotient.mk (Germ.Orbit.orbitSetoid p) (pullback p a X))

def graphs (E : Extension) (p : Nat.Primes) (a : ℝ) : Graphs surface where
  Z := assign E
  diagonal := evaluate p a
  degree _ := ruling₁ _
  codegree _ := ruling₂ _

variable (E : Extension) (p : Nat.Primes) (a : ℝ)

theorem restriction_map (h : Coeff) :
    pullback p a (coeffClass (graphs E p a) h) = slices p a h := by
  change pullback p a (assign E (weight h.val)) = _
  rw [assign_eq, pullback_graph]

theorem descent : Descends (graphs E p a) := by
  apply Germ.Orbit.surface_descent (graphs E p a) (slices p a) (fun _ => rfl)
  intro h k he
  rw [← restriction_map E p a h, ← restriction_map E p a k, he]

theorem evaluate_eq (X : Classes) : evaluate p a X = K (row X.1) :=
  Germ.Orbit.diagonal_eq (pullback p a X)

/-- The orbit quotient and choice of fibre do not change the evaluation. -/
theorem evaluate_independent (q : Nat.Primes) (b : ℝ) : evaluate p a = evaluate q b := by
  funext X
  rw [evaluate_eq, evaluate_eq]

/-- The comparison uses the fundamental-domain calculation before taking
the limit. No positivity, index theorem or target pairing is a premise. -/
theorem compare_graphs (F G : Band) :
    surface.pair (graph F) (graph G) = evaluate p a (graph (compose F G)) := by
  change pairing (graph F) (graph G) = _
  rw [pairing_graph]
  change intersection F G =
    Germ.trace calibration (classOf (coefficient (graph (compose F G))))
  have he : coefficient (graph (compose F G)) = composed F G :=
    Subtype.ext (row_smear _)
  rw [he]
  unfold intersection Germ.trace
  simp only [truncate_eq]

def tested (f : T) : Coeff :=
  ⟨(f : C_c(ℝ, ℝ)), f.property.1.of_le (by exact_mod_cast le_top),
    (f : C_c(ℝ, ℝ)).hasCompactSupport⟩

theorem cls_eq (f : T) : (graphs E p a).cls f = graph (smear (tested f)) :=
  assign_eq E (tested f)

theorem composed_tested (f g : T) :
    composed (smear (tested f)) (smear (tested g)) = mixed f g := by
  apply Subtype.ext
  change convolution (smear (tested f)) (smear (tested g)) = corr f g
  rw [convolution, row_smear, row_smear]
  rfl

theorem product_eq (f g : T) :
    (graphs E p a).Z (product f g) =
      graph (compose (smear (tested f)) (smear (tested g))) := by
  change assign E (product f g) = _
  rw [compose, composed_tested, product, weight_conv]
  exact assign_eq E (mixed f g)

theorem comparison (f g : T) :
    surface.pair ((graphs E p a).cls f) ((graphs E p a).cls g) =
      Germ.trace calibration (classOf (mixed f g)) := by
  rw [cls_eq, cls_eq, compare_graphs p a, compose, composed_tested]
  change Germ.trace calibration (classOf (coefficient (graph (smear (mixed f g))))) = _
  have he : coefficient (graph (smear (mixed f g))) = mixed f g :=
    Subtype.ext (row_smear _)
  rw [he]

theorem intersections : Intersections (graphs E p a) where
  compose f g := by
    rw [cls_eq, cls_eq, product_eq]
    exact compare_graphs p a _ _
  localTerms f g := by
    change evaluate p a (assign E (product f g)) = _
    rw [product, weight_conv, infinity_weight]
    change evaluate p a (assign E (weight (mixed f g).val)) = _
    rw [assign_eq, evaluate_eq]
    change K (row (smear (mixed f g))) = _
    rw [row_smear, K]
    simp only [orbit_weight]
    rfl

/-- The extension is linear even on continuous compactly supported inputs,
where the transverse part depends on E. -/
def smearContinuous (E : Extension) : C_c(ℝ, ℝ) →ₗ[ℝ] Classes where
  toFun f := assign E (weight f)
  map_add' f g := by
    have hb (h : C_c(ℝ, ℝ)) : Integrable (weight h) :=
      ((show Continuous (fun x : ℝ => exp (-x/2)) by fun_prop).mul h.continuous)
        |>.integrable_of_hasCompactSupport h.hasCompactSupport.mul_left
    have hf (h : C_c(ℝ, ℝ)) : Integrable (fun x => weight h x * exp x) :=
      ((show Continuous (weight h) by unfold weight; fun_prop).mul continuous_exp)
        |>.integrable_of_hasCompactSupport (h.hasCompactSupport.mul_left.mul_right)
    have hw : weight (f+g : C_c(ℝ, ℝ)) = weight f + weight g := by
      funext x
      simp [weight, mul_add]
    simp only [assign, center_weight, Prod.mk_add_mk]
    rw [hw, CompactlySupportedContinuousMap.coe_add, map_add]
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (hf f) (hf g), integral_add (hb f) (hb g)]
  map_smul' r f := by
    have hw : weight (r • f : C_c(ℝ, ℝ)) = r • weight f := by
      funext x
      simp [weight, mul_left_comm]
    simp only [assign, center_weight]
    rw [hw, CompactlySupportedContinuousMap.coe_smul, map_smul]
    simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
      RingHom.id_apply]

theorem cutoff_comparison : CutoffComparison (graphs E p a) := by
  intro f g
  rw [comparison, trace_mixed]
  exact diagonal_limit f g

/-- A closed witness for the entire pre-index part of N6. -/
theorem surface_witness :
    ∃ S : Surface, ∃ G : Graphs S, Descends G ∧ CutoffComparison G ∧ Intersections G := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact ⟨surface, graphs extension q 0, descent extension q 0,
    cutoff_comparison extension q 0, intersections extension q 0⟩

/-- Exact remaining index problem, including bands with nonzero moments. -/
theorem index_iff :
    (∀ X : surface.Cl, surface.pair X surface.F₁ = 0 → surface.pair X surface.F₂ = 0 →
      surface.pair X X ≤ 0) ↔
    ∀ F : Band, intersection F F ≤ 2 * forward F * backward F := by
  constructor
  · intro h F
    have he := h (F, 0, 0) (ruling₁ _) (ruling₂ _)
    change pairing (F, 0, 0) (F, 0, 0) ≤ 0 at he
    simp only [pairing] at he
    linarith
  · intro h X h₁ h₂
    change Classes at X
    rw [ruling₁] at h₁
    rw [ruling₂] at h₂
    change pairing X X ≤ 0
    rw [pairing, h₁, h₂]
    linarith [h X.1]

end
end WeilF1.Geometry.Plane
