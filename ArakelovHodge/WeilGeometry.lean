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

private theorem density (a b c r s t u : ℝ) (e : r * t = s)
    (e' : u * t = 1) (e'' : r * s = 1) :
    (r * a + r * b - 2 * u * c) * t = (a + b - 2 * r * c) * s := by
  linear_combination (a + b) * e - 2 * c * e' + 2 * c * e''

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
  exact congrArg (fun z : ℝ => z / (exp x - exp (-x)))
    (density (h x) (h (-x)) (h 0) _ _ _ _ e e' e'')

/-- Separate the class construction and its ruling degrees from the intersection
calculation. Only the indicated tests and their products constrain the total map Z. -/
structure Graphs (S : Surface) where
  Z : (ℝ → ℝ) → S.Cl
  /-- Regularized intersection with the diagonal. It need not be represented
  by any class of finite self-intersection. -/
  diagonal : S.Cl → ℝ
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
  compose : ∀ f g, S.pair (G.cls f) (G.cls g) = G.diagonal (G.Z (product f g))
  localTerms : ∀ f g, G.diagonal (G.Z (product f g)) =
    infinityTerm (product f g) + ∑' p : Nat.Primes, orbit p (product f g)

theorem kernel (I : Intersections G) (f g : T) :
    S.pair (G.cls f) (G.cls g) = B f g := by
  rw [I.compose, I.localTerms, product, weight_conv, infinity_weight]
  simp only [orbit_weight, B, K]

/-- A stronger proposal represents diagonal evaluation by an ordinary class.
It would force a uniform bound over *all* tests. The main reduction does not
require this. Projection removes the two degrees of the proposed representative. -/
theorem diagonal_bound (A : S.Sections) (I : Intersections G) (Δ : S.Cl)
    (rep : ∀ f, G.diagonal (G.cls f) = S.pair (G.cls f) Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, G.diagonal (G.cls f) ^ 2 ≤ C * (-B f f) := by
  let E := S.add Δ (S.add (S.smul (-S.pair Δ S.F₂) S.F₁) (S.smul (-S.pair Δ S.F₁) S.F₂))
  have h21 : S.pair S.F₂ S.F₁ = 1 := (S.pair_symm _ _).trans S.F12
  have e1 : S.pair E S.F₁ = 0 := by simp [E, S.pair_add, S.pair_smul, S.F11, h21]
  have e2 : S.pair E S.F₂ = 0 := by simp [E, S.pair_add, S.pair_smul, S.F22, S.F12]
  have he : S.pair E E ≤ 0 := A.weak.hodge E e1 e2
  refine ⟨-S.pair E E, neg_nonneg.mpr he, ?_⟩
  intro f
  obtain ⟨d1, d2⟩ := G.orthogonal f
  have hd : S.pair (G.cls f) E = S.pair (G.cls f) Δ := by
    simp [E, S.pair_add_right, S.pair_smul_right, d1, d2]
  rw [rep, ← hd, ← kernel G I]
  rcases eq_or_lt_of_le he with hz | hn
  · have hr : S.pair E (G.cls f) = 0 := A.weak.radical (D := E) e1 e2 hz (G.cls f)
    rw [S.pair_symm (G.cls f) E, hr, hz]
    simp
  let U := S.add (S.smul (S.pair E E) (G.cls f)) (S.smul (-S.pair (G.cls f) E) E)
  have hu : S.pair U U ≤ 0 := A.weak.hodge U
    (by change S.pair U S.F₁ = 0; simp [U, S.pair_add, S.pair_smul, d1, e1])
    (by change S.pair U S.F₂ = 0; simp [U, S.pair_add, S.pair_smul, d2, e2])
  simp only [U, S.pair_add, S.pair_smul, S.pair_add_right, S.pair_smul_right,
    S.pair_symm E (G.cls f)] at hu
  apply le_of_mul_le_mul_left _ (neg_pos.mpr hn)
  linarith only [hu]

/-- Purely analytic obstruction. The shrinking tests in docs/n6.md give a
paper argument for this predicate. Its analytic proof remains to be formalized. -/
def Concentration : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ f h : T,
    ⇑(h : C_c(ℝ, ℝ)) =
      (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (f : C_c(ℝ, ℝ)) (-x)) ∧
    C * (-B h h) < B f f ^ 2

theorem no_diagonal (A : S.Sections) (I : Intersections G) (hc : Concentration) :
    ¬ ∃ Δ, ∀ f, G.diagonal (G.cls f) = S.pair (G.cls f) Δ := by
  rintro ⟨Δ, rep⟩
  obtain ⟨C, hC, bound⟩ := diagonal_bound G A I Δ rep
  obtain ⟨f, h, eq, bad⟩ := hc C hC
  have ident : G.diagonal (G.cls h) = B f f := by
    rw [← kernel G I f f, I.compose, product, weight_conv, Graphs.cls, eq]
  have good := bound h
  rw [ident] at good
  exact (not_lt_of_ge good) bad

/-- A numerical test for independence. A null test class pairs to zero with
every ambient class, including classes outside the image of the tests. -/
theorem radical_iff (A : S.Sections) (I : Intersections G) (f : T) :
    (∀ C, S.pair (G.cls f) C = 0) ↔ B f f = 0 := by
  rw [← kernel G I]
  exact ⟨fun h => h _, fun h =>
    A.weak.radical (D := G.cls f) (G.orthogonal f).1 (G.orthogonal f).2 h⟩

/-- The core projection removes no further terms on these normalized graphs. -/
theorem projected (A : S.Sections) (I : Intersections G) {n : ℕ} (t : Fin n → T) :
    proj (gram A.weak.toF1Square.pair
      (F1Square.Linear.fam (S := A.weak.toF1Square) (G.cls ∘ t))) =
      fun i j => B (t i) (t j) := by
  funext i j
  simp only [proj, gram, F1Square.Linear.fam_ix, F1Square.Linear.fam_r1,
    F1Square.Linear.fam_r2, Function.comp_apply]
  change S.pair (G.cls (t i)) (G.cls (t j)) -
    S.pair (G.cls (t i)) S.F₁ * S.pair (G.cls (t j)) S.F₂ -
    S.pair (G.cls (t i)) S.F₂ * S.pair (G.cls (t j)) S.F₁ = _
  rw [(G.orthogonal (t i)).1, (G.orthogonal (t i)).2, zero_mul, zero_mul,
    sub_zero, sub_zero, kernel G I]

theorem finite_kernel (A : S.Sections) (I : Intersections G) {n : ℕ} (t : Fin n → T) :
    NegSemiDef (fun i j => B (t i) (t j)) := by
  rw [← projected G A I t]
  exact A.weak.toLinear.kernel_negSemiDef _

/-- Independence concerns numerical classes. Repetitions and null directions
must be allowed in the kernel theorem. -/
theorem independent_iff (A : S.Sections) (I : Intersections G) {n : ℕ} (t : Fin n → T) :
    A.weak.NumIndep (G.cls ∘ t) ↔ NegDef (fun i j => B (t i) (t j)) := by
  have e : gram A.weak.pair (G.cls ∘ t) = fun i j => B (t i) (t j) :=
    funext fun i => funext fun j => kernel G I _ _
  rw [← e]
  constructor
  · exact fun h => A.weak.toF1Square.hodge (G.cls ∘ t) (fun i => G.orthogonal _) h
  · intro h v hv
    refine ⟨A.weak.comb n (G.cls ∘ t) v, ?_⟩
    have hq := h v hv
    rw [A.weak.Q_gram_comb] at hq
    exact ne_of_lt hq

/-- The *same* smeared classes work for every pair of tests. -/
theorem realization (A : S.Sections) (I : Intersections G) : WeilF1.Realization :=
  ⟨A.weak.toF1Square, A.weak.toLinear, G.cls, G.orthogonal, kernel G I⟩

end
end WeilF1.Geometry
