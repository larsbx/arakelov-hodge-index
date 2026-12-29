import Mathlib
import SpecZNeg2

/-!
# Weil's criterion (verbatim) and the `F₁`-square realization: an equivalence (N3)

The definitions `weilArchimedean`, `weilNonArchimedean`, `IsTestFunction` and the
statement `WeilCriterion` are copied **verbatim** from
`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(commit `33c6437`, Apache License 2.0, © 2026 The Formal Conjectures Authors). There
`weil_positivity_criterion` is stated without proof. Here the same statement is a named
`Prop`, `WeilCriterion`, and appears **only as a hypothesis**.

## Results (proof ladder N3)

Write `T` for the smooth, compactly supported test functions (`testSpace`, an `ℝ`-subspace
of `C_c(ℝ, ℝ)`), `ǧ x = g (-x)`, and `K h = weilArchimedean h + Σ_p weilNonArchimedean p h`.
`Realization` asks for a linear `F1Square ℝ` with classes `Γ_g` (`g ∈ T`), `Γ_g ⊥ F₁, F₂`,
and `Γ_f · Γ_g = K(f ⋆ ǧ)`.

* **(a)** `Realization.le_zero`: a realization gives `K(g ⋆ ǧ) ≤ 0` for every `g ∈ T`.
  One class is enough (`F1Square.Linear.sq_nonpos`); there is no finite-to-full step.
* **(b)** `realization_of`: conversely, Weil positivity on `T` gives a realization. It goes
  through the core `WeakF1 ℝ` on `T × ℝ²` (`weilSpace`). The analytic content is that
  `B(f, g) = K(f ⋆ ǧ)` is **bilinear and symmetric** on `T` (`B_add`, `B_smul`, `B_symm`):
  - the Archimedean integrand is integrable for `C¹`, compactly supported `h`
    (`archTerm_integrableOn`, via `|integrand| ≤ A e^{-x/2}`);
  - the prime sums are finite for compactly supported `h` (`naTerm_summable`,
    `primes_summable`);
  - `K` sees only the even part of `h` (`K_neg`), and `(g ⋆ f̌)(x) = (f ⋆ ǧ)(-x)`.
* **(c)** `realization_iff_RH`: `WeilCriterion → (Realization ↔ RiemannHypothesis)`.

**Not claimed.** Nothing here constructs `Spec ℤ ×_{𝔽₁} Spec ℤ` or its classes `Γ_g`
geometrically (ladder N6). Nothing here proves Weil's criterion (ladder N4) or RH.
`realization_iff_RH` only moves RH, through the criterion, into the existence of the
interface data.
-/

open Real MeasureTheory
open scoped CompactlySupported Convolution ContDiff

namespace WeilF1

/-- The additive Archimedean factor appearing in the Weil criterion. -/
noncomputable def weilArchimedean (f : ℝ → ℝ) : ℝ :=
  ((4 * π).log + eulerMascheroniConstant) * f 0 +
    ∫ x in Set.Ioi 0, (f x + f (-x) - 2 * exp (-x / 2) * f 0) * exp (x / 2) / (exp x - exp (-x))

/-- The additive non-Archimedean factor appearing in the Weil criterion. -/
noncomputable def weilNonArchimedean (p : ℕ) (f : ℝ → ℝ) : ℝ :=
    log p * ∑' m : ℕ, exp (-(m + 1) * log p / 2) * (f ((m + 1) * log p) + f (-(m + 1) * log p))

/-- The additive condition on test functions. -/
def IsTestFunction (g : ℝ → ℝ) : Prop := ∫ x, g x * exp (x / 2) = 0 ∧ ∫ x, g x * exp (-x / 2) = 0

/-- **Weil's positivity criterion**, the statement of `weil_positivity_criterion` in
formal-conjectures, word for word. A **hypothesis** here, never an axiom. -/
def WeilCriterion : Prop :=
    RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0


/-- `h` vanishes outside `[-R, R]`. -/
theorem exists_bound {h : ℝ → ℝ} (hc : HasCompactSupport h) : ∃ R, ∀ x, R < |x| → h x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx => ?_⟩
  by_contra hne
  have := hR (subset_tsupport h hne)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

/-- The `m`-th term of `weilNonArchimedean p h`. -/
noncomputable def naTerm (p : ℕ) (h : ℝ → ℝ) (m : ℕ) : ℝ :=
  exp (-(m + 1) * log p / 2) * (h ((m + 1) * log p) + h (-(m + 1) * log p))

theorem weilNonArchimedean_eq (p : ℕ) (h : ℝ → ℝ) :
    weilNonArchimedean p h = log p * ∑' m, naTerm p h m := rfl

theorem naTerm_eq_zero {p : ℕ} (hp : 1 < p) {h : ℝ → ℝ} {R : ℝ}
    (hR : ∀ x, R < |x| → h x = 0) {m : ℕ} (hm : R < (m + 1) * log p) : naTerm p h m = 0 := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp)
  have hpos : 0 < ((m:ℝ) + 1) * log p := by positivity
  rw [naTerm, hR _ (by rwa [abs_of_pos hpos]),
    hR _ (by rwa [neg_mul, abs_neg, abs_of_pos hpos])]; simp

theorem naTerm_summable {p : ℕ} (hp : 1 < p) {h : ℝ → ℝ} {R : ℝ}
    (hR : ∀ x, R < |x| → h x = 0) : Summable (naTerm p h) := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp)
  refine summable_of_ne_finset_zero (s := Finset.range (⌈R / log p⌉₊ + 1)) fun m hm => ?_
  apply naTerm_eq_zero hp hR
  rw [Finset.mem_range, not_lt] at hm
  have h1 : R / log p < m := Nat.lt_of_ceil_lt (by omega)
  have : R < m * log p := (div_lt_iff₀ hl).mp h1
  nlinarith


theorem weilNonArchimedean_eq_zero {p : ℕ} (hp : 1 < p) {h : ℝ → ℝ} {R : ℝ}
    (hR : ∀ x, R < |x| → h x = 0) (hpR : R < log p) : weilNonArchimedean p h = 0 := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp)
  have : ∀ m : ℕ, naTerm p h m = 0 := fun m => naTerm_eq_zero hp hR (by nlinarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
  simp only [weilNonArchimedean_eq, this, tsum_zero, mul_zero]

theorem primes_summable {h : ℝ → ℝ} {R : ℝ} (hR : ∀ x, R < |x| → h x = 0) :
    Summable fun p : Nat.Primes => weilNonArchimedean p h := by
  refine summable_of_ne_finset_zero
    (s := (Finset.range (⌈exp R⌉₊ + 1)).preimage (fun p : Nat.Primes => (p : ℕ))
      Subtype.val_injective.injOn) fun p hp => ?_
  replace hp : ¬ (p : ℕ) < ⌈exp R⌉₊ + 1 := fun h => hp (Finset.mem_preimage.mpr (Finset.mem_range.mpr h))
  rw [not_lt] at hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast p.2.one_lt
  apply weilNonArchimedean_eq_zero p.2.one_lt hR
  rw [← exp_lt_exp, exp_log (by linarith)]
  exact Nat.lt_of_ceil_lt (by omega)

theorem weilNonArchimedean_add {p : ℕ} (hp : 1 < p) {h h' : ℝ → ℝ} {R R' : ℝ}
    (hR : ∀ x, R < |x| → h x = 0) (hR' : ∀ x, R' < |x| → h' x = 0) :
    weilNonArchimedean p (h + h') = weilNonArchimedean p h + weilNonArchimedean p h' := by
  have e : naTerm p (h + h') = fun m => naTerm p h m + naTerm p h' m := by
    funext m; simp only [naTerm, Pi.add_apply]; ring
  rw [weilNonArchimedean_eq, e, (naTerm_summable hp hR).tsum_add (naTerm_summable hp hR'),
    mul_add]; rfl

theorem weilNonArchimedean_smul (p : ℕ) (c : ℝ) (h : ℝ → ℝ) :
    weilNonArchimedean p (c • h) = c * weilNonArchimedean p h := by
  have e : naTerm p (c • h) = fun m => c * naTerm p h m := by
    funext m; simp only [naTerm, Pi.smul_apply, smul_eq_mul]; ring
  rw [weilNonArchimedean_eq, e, tsum_mul_left]; rw [weilNonArchimedean_eq]; ring


/-- The integrand of `weilArchimedean h`. -/
noncomputable def archTerm (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (h x + h (-x) - 2 * exp (-x / 2) * h 0) * exp (x / 2) / (exp x - exp (-x))

theorem weilArchimedean_eq (h : ℝ → ℝ) : weilArchimedean h =
    ((4 * π).log + eulerMascheroniConstant) * h 0 + ∫ x in Set.Ioi 0, archTerm h x := rfl

/-- Pointwise bound: `|archTerm h x| ≤ A e^{-x/2}` on `x > 0`, from a Lipschitz bound
`|N| ≤ c x` near `0` and a sup bound `|N| ≤ 4M` far out, where `N` is the numerator. -/
theorem archTerm_bound {h : ℝ → ℝ} {Lc M : ℝ} (hL0 : 0 ≤ Lc)
    (hL : ∀ x y, |h x - h y| ≤ Lc * |x - y|) (hM : ∀ x, |h x| ≤ M) {x : ℝ} (hx : 0 < x) :
    |archTerm h x| ≤ (2 * Lc + |h 0| + 8 * M) / 2 * exp (-(1/2) * x) := by
  set N := h x + h (-x) - 2 * exp (-x / 2) * h 0
  set A := (2 * Lc + |h 0| + 8 * M) / 2
  set a := exp (x / 2)
  set b := exp (-x / 2)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hab : a * b = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hb1 : b ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hb2 : 1 - x / 2 ≤ b := by have := add_one_le_exp (-x / 2); linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  -- `|N| ≤ c x`
  have hN1 : |N| ≤ (2 * Lc + |h 0|) * x := by
    have e1 := hL x 0; have e2 := hL (-x) 0
    rw [sub_zero, abs_of_pos hx] at e1; rw [sub_zero, abs_neg, abs_of_pos hx] at e2
    have e3 : |2 * h 0 * (1 - b)| ≤ |h 0| * x := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by linarith : 0 ≤ 1 - b)]
      nlinarith [abs_nonneg (h 0)]
    have : N = (h x - h 0) + (h (-x) - h 0) + 2 * h 0 * (1 - b) := by simp only [N, b]; ring
    rw [this]
    calc _ ≤ |h x - h 0| + |h (-x) - h 0| + |2 * h 0 * (1 - b)| := abs_add_three _ _ _
      _ ≤ _ := by nlinarith
  -- `|N| ≤ 4 M`
  have hN2 : |N| ≤ 4 * M := by
    have : |2 * b * h 0| ≤ 2 * M := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hb]; nlinarith [hM 0, abs_nonneg (h 0)]
    calc |N| ≤ |h x| + |h (-x)| + |2 * b * h 0| := by
          simp only [N, b]; exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by linarith [hM x, hM (-x)]
  have hNA : |N| ≤ A := by simp only [A]; linarith [abs_nonneg (h 0)]
  -- `a⁴ = e^{2x} ≥ 1 + 2x`
  have ha4 : 1 + 2 * x ≤ a ^ 4 := by
    have : a ^ 4 = exp (2 * x) := by rw [← exp_nat_mul]; ring_nf
    rw [this]; linarith [add_one_le_exp (2 * x)]
  have hx1 : exp x = a * a := by rw [← exp_add]; ring_nf
  have hx2 : exp (-x) = b * b := by rw [← exp_add]; ring_nf
  have hx3 : exp (-(1/2) * x) = b := by simp only [b]; ring_nf
  have hden : 0 < a * a - b * b := by nlinarith
  rw [archTerm, hx1, hx2, hx3, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hden,
    div_le_iff₀ hden]
  -- `A b (a² - b²) - |N| a = b³ ((A - |N|) a⁴ - A)` since `ab = 1`
  have key : A * b * (a * a - b * b) - |N| * a = b ^ 3 * ((A - |N|) * a ^ 4 - A) := by
    linear_combination (-(A * a ^ 2 * b * (1 + a * b)) + |N| * a * (a ^ 2 * b ^ 2 + a * b + 1)) * hab
  have h4 : A ≤ (A - |N|) * a ^ 4 := by
    have : x * |N| ≤ x * (4 * M) := mul_le_mul_of_nonneg_left hN2 hx.le
    calc A ≤ (A - |N|) * (1 + 2 * x) := by simp only [A] at *; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ha4 (by linarith)
  nlinarith [pow_pos hb 3]


theorem archTerm_integrableOn {h : ℝ → ℝ} (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    IntegrableOn (archTerm h) (Set.Ioi 0) := by
  obtain ⟨Lc, hL⟩ := hd.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  obtain ⟨M, hM⟩ := hd.continuous.bounded_above_of_compact_support hc
  have hL' : ∀ x y, |h x - h y| ≤ Lc * |x - y| := fun x y => by
    simpa [Real.dist_eq] using hL.dist_le_mul x y
  have hm : Measurable h := hd.continuous.measurable
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1/2)).const_mul
    ((2 * Lc + |h 0| + 8 * M) / 2)) ?_ ?_
  · have : Measurable (archTerm h) := by unfold archTerm; fun_prop
    exact this.aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact archTerm_bound Lc.2 hL' (fun x => by simpa using hM x) hx

theorem weilArchimedean_add {h h' : ℝ → ℝ} (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hd' : ContDiff ℝ 1 h') (hc' : HasCompactSupport h') :
    weilArchimedean (h + h') = weilArchimedean h + weilArchimedean h' := by
  have e : archTerm (h + h') = fun x => archTerm h x + archTerm h' x := by
    funext x; simp only [archTerm, Pi.add_apply]; ring
  rw [weilArchimedean_eq, weilArchimedean_eq, weilArchimedean_eq, e,
    integral_add (archTerm_integrableOn hd hc) (archTerm_integrableOn hd' hc'), Pi.add_apply]
  ring

theorem weilArchimedean_smul (c : ℝ) (h : ℝ → ℝ) :
    weilArchimedean (c • h) = c * weilArchimedean h := by
  have e : archTerm (c • h) = fun x => c * archTerm h x := by
    funext x; simp only [archTerm, Pi.smul_apply, smul_eq_mul]; ring
  rw [weilArchimedean_eq, weilArchimedean_eq, e, integral_const_mul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `K(h) = weilArchimedean h + Σ_p weilNonArchimedean p h`. -/
noncomputable def K (h : ℝ → ℝ) : ℝ := weilArchimedean h + ∑' p : Nat.Primes, weilNonArchimedean p h

theorem K_add {h h' : ℝ → ℝ} (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hd' : ContDiff ℝ 1 h') (hc' : HasCompactSupport h') : K (h + h') = K h + K h' := by
  obtain ⟨R, hR⟩ := exists_bound hc
  obtain ⟨R', hR'⟩ := exists_bound hc'
  have e : (fun p : Nat.Primes => weilNonArchimedean p (h + h')) =
      fun p : Nat.Primes => weilNonArchimedean p h + weilNonArchimedean p h' :=
    funext fun p => weilNonArchimedean_add p.2.one_lt hR hR'
  rw [K, K, K, weilArchimedean_add hd hc hd' hc', e,
    (primes_summable hR).tsum_add (primes_summable hR')]
  ring

theorem K_smul (c : ℝ) (h : ℝ → ℝ) : K (c • h) = c * K h := by
  simp only [K, weilArchimedean_smul, weilNonArchimedean_smul, tsum_mul_left]; ring

/-- `K` only sees the even part: `K(h ∘ neg) = K h`. -/
theorem K_neg (h : ℝ → ℝ) : K (fun x => h (-x)) = K h := by
  have e1 : archTerm (fun x => h (-x)) = archTerm h := by
    funext x; simp only [archTerm, neg_neg, neg_zero]; ring
  have e2 : ∀ p, weilNonArchimedean p (fun x => h (-x)) = weilNonArchimedean p h := fun p => by
    simp only [weilNonArchimedean, neg_neg, neg_mul]; congr 2; funext m; ring
  simp only [K, weilArchimedean_eq, e1, e2, neg_zero]


/-! ### The test space `T` and the pairing `B(f, g) = K(f ⋆ ǧ)` -/

theorem isTestFunction_add {f g : C_c(ℝ, ℝ)} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    IsTestFunction ⇑(f + g) := by
  have i : ∀ (u : C_c(ℝ, ℝ)) (s : ℝ), Integrable fun x => u x * exp (s * x) := fun u s =>
    (u.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  have e1 : ∀ u : C_c(ℝ, ℝ), (fun x => u x * exp (x / 2)) = fun x => u x * exp ((1/2) * x) :=
    fun u => funext fun x => by ring_nf
  have e2 : ∀ u : C_c(ℝ, ℝ), (fun x => u x * exp (-x / 2)) = fun x => u x * exp ((-1/2) * x) :=
    fun u => funext fun x => by ring_nf
  simp only [IsTestFunction, CompactlySupportedContinuousMap.coe_add, Pi.add_apply, add_mul]
  rw [integral_add (by rw [e1] at *; exact i f _) (by rw [e1]; exact i g _),
    integral_add (by rw [e2]; exact i f _) (by rw [e2]; exact i g _), hf.1, hf.2, hg.1, hg.2]
  simp

/-- `T`: smooth, compactly supported test functions, an `ℝ`-subspace of `C_c(ℝ, ℝ)`. -/
def testSpace : Submodule ℝ C_c(ℝ, ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ IsTestFunction g}
  add_mem' {f g} hf hg := ⟨by rw [CompactlySupportedContinuousMap.coe_add]; exact hf.1.add hg.1,
    isTestFunction_add hf.2 hg.2⟩
  zero_mem' := ⟨by rw [CompactlySupportedContinuousMap.coe_zero]; exact contDiff_const,
    by simp [IsTestFunction]⟩
  smul_mem' c {g} hg := ⟨by rw [CompactlySupportedContinuousMap.coe_smul]; exact hg.1.const_smul c,
    by simp only [IsTestFunction, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_assoc, integral_const_mul, hg.2.1, hg.2.2, mul_zero, and_self]⟩

/-- The test space. -/
abbrev T := ↥testSpace

/-- `(g ⋆ f̌)(x) = (f ⋆ ǧ)(-x)`. -/
theorem convolution_reflect (f g : ℝ → ℝ) :
    (g ⋆ fun x => f (-x)) = fun x => (f ⋆ fun x => g (-x)) (-x) := by
  funext x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  conv_lhs => rw [← integral_add_right_eq_self _ x]
  congr 1; funext t; rw [mul_comm]; congr 2 <;> ring

theorem conv_exists (f g : C_c(ℝ, ℝ)) :
    ConvolutionExists ⇑f (fun x => g (-x)) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  f.hasCompactSupport.convolutionExists_left _ f.continuous
    (g.continuous.comp continuous_neg).locallyIntegrable

theorem conv_contDiff (f : T) (g : C_c(ℝ, ℝ)) :
    ContDiff ℝ 1 (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => g (-x)) :=
  (f : C_c(ℝ, ℝ)).hasCompactSupport.contDiff_convolution_left (n := 1) _
    (f.2.1.of_le (by exact_mod_cast le_top)) (g.continuous.comp continuous_neg).locallyIntegrable

theorem conv_hasCompactSupport (f g : C_c(ℝ, ℝ)) :
    HasCompactSupport (⇑f ⋆ fun x => g (-x)) :=
  f.hasCompactSupport.convolution _ (g.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))

/-- `B(f, g) = K(f ⋆ ǧ)`. -/
noncomputable def B (f g : T) : ℝ := K (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x))

theorem B_add (f f' g : T) : B (f + f') g = B f g + B f' g := by
  unfold B
  rw [Submodule.coe_add, CompactlySupportedContinuousMap.coe_add,
    (conv_exists _ _).add_distrib (conv_exists _ _)]
  exact K_add (conv_contDiff f _) (conv_hasCompactSupport _ _)
    (conv_contDiff f' _) (conv_hasCompactSupport _ _)

theorem B_smul (c : ℝ) (f g : T) : B (c • f) g = c * B f g := by
  unfold B
  rw [Submodule.coe_smul, CompactlySupportedContinuousMap.coe_smul, smul_convolution]
  exact K_smul _ _

theorem B_symm (f g : T) : B f g = B g f := by
  unfold B; rw [convolution_reflect ⇑(f : C_c(ℝ, ℝ)) ⇑(g : C_c(ℝ, ℝ)), K_neg]

theorem B_zero (g : T) : B 0 g = 0 := by
  have := B_add 0 0 g; rw [add_zero] at this; linarith


/-! ### Realization -/

open SpecZNeg2

/-- **Realization.** A linear `F1Square ℝ` with classes `Γ_g` (`g ∈ T`) orthogonal to both
rulings and `Γ_f · Γ_g = K(f ⋆ ǧ)`. -/
def Realization : Prop :=
  ∃ (S : F1Square ℝ) (_ : S.Linear) (Γ : T → S.Cl),
    (∀ g, S.pair (Γ g) S.F₁ = 0 ∧ S.pair (Γ g) S.F₂ = 0) ∧
    ∀ f g, S.pair (Γ f) (Γ g) = K (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x))

/-- **(a)** One class suffices: `Γ_g ⊥ F₁, F₂ ⇒ Γ_g² ≤ 0`. -/
theorem Realization.le_zero (hR : Realization) (g : T) :
    K (⇑(g : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) ≤ 0 := by
  obtain ⟨S, L, Γ, horth, hΓ⟩ := hR
  rw [← hΓ g g]; exact L.sq_nonpos (horth g).1 (horth g).2

/-- The weak-Hodge space on `T × ℝ²`: `(f, a, b) · (g, c, d) = B(f, g) + ad + bc`, with
`F₁ = (0, 1, 0)` and `F₂ = (0, 0, 1)`. Its Hodge index is exactly Weil positivity. -/
noncomputable def weilSpace (hK : ∀ g : T, B g g ≤ 0) : WeakF1 ℝ where
  Cl := T × ℝ × ℝ
  zero := 0
  add := (· + ·)
  smul r v := r • v
  pair v w := B v.1 w.1 + (v.2.1 * w.2.2 + v.2.2 * w.2.1)
  pair_symm v w := by rw [B_symm]; ring
  pair_zero w := by simp [B_zero]
  pair_add u v w := by simp only [Prod.fst_add, Prod.snd_add, B_add]; ring
  pair_smul r v w := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, B_smul]; ring
  F₁ := (0, 1, 0)
  F₂ := (0, 0, 1)
  F11 := by simp [B_zero]
  F22 := by simp [B_zero]
  F12 := by simp [B_zero]
  hodge v h1 h2 := by
    simp only [B_symm v.1 0, B_zero] at h1 h2
    have ha : v.2.1 = 0 := by linarith
    have hb : v.2.2 = 0 := by linarith
    simp only [ha, hb]; linarith [hK v.1]

/-- **(b)** Weil positivity on `T` realizes the classes, through `weilSpace`. -/
theorem realization_of (hK : ∀ g : T,
    K (⇑(g : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) ≤ 0) : Realization :=
  ⟨_, (weilSpace hK).toLinear, fun g => (g, 0, 0),
    fun g => ⟨by show B g 0 + _ = 0; simp [B_symm g 0, B_zero],
      by show B g 0 + _ = 0; simp [B_symm g 0, B_zero]⟩,
    fun f g => by show B f g + _ = _; simp [B]⟩

/-- **(a) + (b).** -/
theorem realization_iff : Realization ↔
    ∀ g : T, K (⇑(g : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) ≤ 0 :=
  ⟨Realization.le_zero, realization_of⟩

/-- **(c)** Under Weil's criterion (a hypothesis), the realization is equivalent to RH. -/
theorem realization_iff_RH (hW : WeilCriterion) : Realization ↔ RiemannHypothesis := by
  rw [realization_iff, show _ ↔ _ from hW]
  exact ⟨fun h g hg ht => h ⟨g, hg, ht⟩, fun h g => h g g.2.1 g.2.2⟩

end WeilF1
