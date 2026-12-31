import ArakelovHodge.SectionBounds
import ArakelovHodge.WeilEquivalence

/-!
# N6. From smeared correspondences to the exact real Weil interface

All weights are written in log coordinates, with measure dx. The local formulas
are from Connes–Consani (Appendix B, (149)–(150)), already pulled back to this
coordinate. No measure transport or existence of a geometric pairing is inferred.
-/

open Real MeasureTheory SpecZNeg2
open scoped CompactlySupported Convolution

namespace WeilF1.Geometry
noncomputable section

/-- The coefficient on the graph of scale exp x. -/
def weight (f : ℝ → ℝ) (x : ℝ) := exp (-x / 2) * f x

/-- Transposition in the uncentred correspondence convention. -/
def adj (u : ℝ → ℝ) (x : ℝ) := exp (-x) * u (-x)

theorem adj_weight (f : ℝ → ℝ) :
    adj (weight f) = weight (fun x => f (-x)) := by
  funext x
  unfold adj weight
  rw [← mul_assoc, ← exp_add]
  ring_nf

theorem weight_conv (f g : ℝ → ℝ) :
    weight f ⋆ adj (weight g) = weight (f ⋆ fun x => g (-x)) := by
  rw [adj_weight]
  funext x
  simp only [weight, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [mul_mul_mul_comm, ← exp_add]
  ring_nf

theorem moments (g : T) :
    (∫ x, weight (g : C_c(ℝ, ℝ)) x * exp x) = 0 ∧
    (∫ x, weight (g : C_c(ℝ, ℝ)) x) = 0 := by
  have h (x : ℝ) : weight (g : C_c(ℝ, ℝ)) x * exp x =
      (g : C_c(ℝ, ℝ)) x * exp (x / 2) := by
    unfold weight
    rw [mul_comm (exp _), mul_assoc, ← exp_add]
    ring_nf
  constructor
  · simp_rw [h]
    exact g.2.2.1
  · simp only [weight, mul_comm (exp _)]
    exact g.2.2.2

/-- Positive return times, with both orientations. -/
def orbit (p : ℕ) (u : ℝ → ℝ) : ℝ :=
  log p * ∑' m : ℕ, (u ((m + 1) * log p) + adj u ((m + 1) * log p))

/-- Log-coordinate version of the regularized real-place intersection. -/
def infinityTerm (u : ℝ → ℝ) : ℝ :=
  (log (4 * π) + eulerMascheroniConstant) * u 0 +
    ∫ x in Set.Ioi 0, (u x + adj u x - 2 * exp (-x) * u 0) * exp x / (exp x - exp (-x))

theorem orbit_weight (p : ℕ) (h : ℝ → ℝ) :
    orbit p (weight h) = weilNonArchimedean p h := by
  rw [orbit, adj_weight, weilNonArchimedean_eq]
  congr 1
  apply tsum_congr
  intro m
  simp only [weight, naTerm, neg_mul, mul_add]

theorem infinity_weight (h : ℝ → ℝ) : infinityTerm (weight h) = weilArchimedean h := by
  rw [infinityTerm, adj_weight, weilArchimedean]
  simp only [weight, neg_zero, zero_div, exp_zero, one_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  have e : exp (-x / 2) * exp x = exp (x / 2) := by rw [← exp_add]; ring_nf
  have e' : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have e'' : exp (-x / 2) * exp (x / 2) = 1 := by
    rw [← exp_add, show -x / 2 + x / 2 = 0 by ring, exp_zero]
  congr 1
  linear_combination (h x + h (-x)) * e - 2 * h 0 * e' + 2 * h 0 * e''

/-- Separate the class construction and its ruling degrees from the intersection
calculation. Only the indicated tests and their products constrain the total map Z. -/
structure Graphs (S : Surface) where
  Z : (ℝ → ℝ) → S.Cl
  diagonal : S.Cl
  degree : ∀ f : C_c(ℝ, ℝ), S.pair (Z (weight f)) S.F₁ = ∫ x, weight f x * exp x
  codegree : ∀ f : C_c(ℝ, ℝ), S.pair (Z (weight f)) S.F₂ = ∫ x, weight f x

variable {S : Surface} (G : Graphs S)

def Graphs.cls (f : T) := G.Z (weight (f : C_c(ℝ, ℝ)))

def product (f g : T) :=
  weight (f : C_c(ℝ, ℝ)) ⋆ adj (weight (g : C_c(ℝ, ℝ)))

theorem Graphs.orthogonal (f : T) :
    S.pair (G.cls f) S.F₁ = 0 ∧ S.pair (G.cls f) S.F₂ = 0 := by
  rw [Graphs.cls, G.degree, G.codegree]
  exact moments f

/-- Both identities concern the same geometric diagonal. Any correction from
composition must be accounted for before using the first one. -/
structure Intersections : Prop where
  compose : ∀ f g, S.pair (G.cls f) (G.cls g) = S.pair (G.Z (product f g)) G.diagonal
  localTerms : ∀ f g, S.pair (G.Z (product f g)) G.diagonal =
    infinityTerm (product f g) + ∑' p : Nat.Primes, orbit p (product f g)

theorem kernel (I : Intersections G) (f g : T) :
    S.pair (G.cls f) (G.cls g) = B f g := by
  rw [I.compose, I.localTerms, product, weight_conv, infinity_weight]
  simp only [orbit_weight, B, K]

/-- A numerical test for independence. A null test class pairs to zero with
every ambient class, including classes outside the image of the tests. -/
theorem radical_iff (A : S.Sections) (I : Intersections G) (f : T) :
    (∀ C, S.pair (G.cls f) C = 0) ↔ B f f = 0 := by
  rw [← kernel G I]
  exact ⟨fun h => h _, fun h =>
    A.weak.radical (D := G.cls f) (G.orthogonal f).1 (G.orthogonal f).2 h⟩

/-- The *same* smeared classes work for every pair of tests. -/
theorem realization (A : S.Sections) (I : Intersections G) : WeilF1.Realization :=
  ⟨A.weak.toF1Square, A.weak.toLinear, G.cls, G.orthogonal, kernel G I⟩

end
end WeilF1.Geometry
