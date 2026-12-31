import ArakelovHodge.GermTrace

/-!
# N6. Principal changes on a scaling orbit

Real-weighted version of the telescoping argument in Connes–Consani,
Geometry of the scaling site, Proposition 5.4. The slope on an interval
is recorded at its right endpoint. The input slices are a proposed
restriction model, not a construction of the arithmetic surface.
-/

open Real Set
namespace WeilF1.Geometry.Germ.Orbit
noncomputable section

variable {p : Nat.Primes}

abbrev Circle (p : Nat.Primes) := AddCircle (log (p : ℕ))
abbrev Divisors (p : Nat.Primes) := Circle p →₀ ℝ

/-- A PL function on one period in the multiplicative coordinate. The
incoming slope at the first vertex includes the derivative of dilation. -/
structure Loop (p : Nat.Primes) where
  N : ℕ
  x : ℕ → ℝ
  value : ℕ → ℝ
  slope : ℕ → ℝ
  pos : 0 < x 0
  increasing : ∀ i < N, x i < x (i+1)
  period : x N = (p : ℕ) * x 0
  closes : value N = value 0
  incoming : slope 0 = (p : ℕ) * slope N
  linear : ∀ i < N, value (i+1) - value i = (x (i+1) - x i) * slope (i+1)

def Loop.divisor (L : Loop p) : Divisors p :=
  ∑ i ∈ Finset.range L.N,
    Finsupp.single (log (L.x i) : Circle p) (L.x i * (L.slope (i+1) - L.slope i))

def degree (p : Nat.Primes) : Divisors p →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun _ => LinearMap.id)

theorem degree_single (a : Circle p) (c : ℝ) :
    degree p (Finsupp.single a c) = c := by
  rw [degree, Finsupp.lsum_single]
  rfl

theorem degree_divisor (L : Loop p) : degree p L.divisor = 0 := by
  let u := fun i => L.x i * L.slope i - L.value i
  unfold Loop.divisor
  rw [map_sum]
  calc
    _ = ∑ i ∈ Finset.range L.N, (u (i+1) - u i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [degree_single]
      unfold u
      linarith only [L.linear i (Finset.mem_range.mp hi)]
    _ = 0 := by
      rw [Finset.sum_range_sub]
      unfold u
      rw [L.period, L.incoming, L.closes]
      ring

def principal (p : Nat.Primes) : Submodule ℝ (Divisors p) :=
  Submodule.span ℝ (Set.range (Loop.divisor (p := p)))

theorem principal_le_ker (p : Nat.Primes) : principal p ≤ LinearMap.ker (degree p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L, rfl⟩
  exact LinearMap.mem_ker.mpr (degree_divisor L)

abbrev Pic (p : Nat.Primes) := Divisors p ⧸ principal p

def classDegree (p : Nat.Primes) : Pic p →ₗ[ℝ] ℝ :=
  (principal p).liftQ (degree p) (principal_le_ker p)

/-- One orbit divisor for each labelled rational crossing. Its degree
comes from the local equation. There is no assumption on its trace. -/
structure Slices (p : Nat.Primes) where
  coeff : Coeff
  cycle : ℕ → ℕ → Divisors p
  restricts : ∀ n m : ℕ, 0 < n → 0 < m →
    degree p (cycle n m) = order (chart coeff n m)

/-- The model is inhabited for every coefficient. This places a computed
contact at one point and does not assert a global geometric origin. -/
def pointSlices (h : Coeff) (a : Circle p) : Slices p where
  coeff := h
  cycle n m := Finsupp.single a (order (chart h n m))
  restricts _ _ _ _ := degree_single _ _

def Slices.classes (d : Slices p) (n m : ℕ) : Pic p :=
  if 0 < n ∧ 0 < m then (principal p).mkQ (d.cycle n m) else 0

/-- Change local representatives independently at every crossing. -/
def Slices.move (d : Slices p) (L : ℕ → ℕ → Loop p) : Slices p where
  coeff := d.coeff
  cycle n m := d.cycle n m + (L n m).divisor
  restricts n m hn hm := by rw [map_add, degree_divisor, add_zero, d.restricts n m hn hm]

theorem Slices.move_classes (d : Slices p) (L : ℕ → ℕ → Loop p) :
    (d.move L).classes = d.classes := by
  funext n m
  have hz : (principal p).mkQ (L n m).divisor = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨L n m, rfl⟩
  simp only [classes, move, map_add, hz, add_zero]

theorem degree_classes (d : Slices p) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    classDegree p (d.classes n m) = folded d.coeff (ratio n m) := by
  rw [Slices.classes, ite_eq_left ⟨hn, hm⟩]
  exact (d.restricts n m hn hm).trans (chart_order _ hn hm).value

theorem equivalent {d e : Slices p} (he : d.classes = e.classes) :
    Equivalent d.coeff e.coeff := by
  apply (equivalent_iff _ _).mpr
  have h : EqOn (folded d.coeff) (folded e.coeff) ratios := by
    rintro _ ⟨n, m, hn, hm, rfl⟩
    rw [← degree_classes d hn hm, ← degree_classes e hn hm, he]
  funext x
  exact h.closure (continuous_folded _) (continuous_folded _) (ratios_dense x)

def orbitSetoid (p : Nat.Primes) : Setoid (Slices p) := Setoid.ker Slices.classes

def diagonal (κ : ℝ) : Quotient (orbitSetoid p) → ℝ :=
  Quotient.lift (fun d => trace κ (classOf d.coeff))
    (fun d e h => congrArg (trace κ)
      (show classOf d.coeff = classOf e.coeff from Quotient.sound (equivalent h)))

theorem diagonal_eq (d : Slices p) :
    diagonal calibration (Quotient.mk (orbitSetoid p) d) = K d.coeff.val :=
  trace_class _

/-- Sufficient restriction data on a prospective surface. Principal changes
in the slices require no separate invariance assumption on the kernel. -/
theorem surface_descent {S : Surface} (G : Graphs S) (D : Coeff → Slices p)
    (rep : ∀ h, (D h).coeff = h)
    (restricts : ∀ h k, coeffClass G h = coeffClass G k → (D h).classes = (D k).classes) :
    Descends G := by
  apply descends G
  intro h k he
  simpa only [rep] using equivalent (restricts h k he)

end
end WeilF1.Geometry.Germ.Orbit
