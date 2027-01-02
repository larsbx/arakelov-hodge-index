import ArakelovHodge.WeilProved

/-!
# The support filtration of the realization (proof ladder N6)

By N3 and N4, `Realization ↔ RiemannHypothesis` is a theorem, so constructing the classes `Γ_g`
(N6) is as hard as RH. This file splits N6 by the support of the test functions:

* `suppSpace a`: the test functions vanishing outside `[-a, a]`, a subspace of `T`;
* `RealizationOn V`: the realization for the test functions of a subspace `V ≤ T`;
  `realizationOn_iff`: it is equivalent to `K(g ⋆ ǧ) ≤ 0` on `V`, through a `WeakF1 ℝ` on `V × ℝ²`;
* `realization_iff_forall_supp`: `Realization ↔ ∀ a, RealizationOn (suppSpace a)`, so
  `riemannHypothesis_iff_forall_supp : RiemannHypothesis ↔ ∀ a, RealizationOn (suppSpace a)`;
* `local_realization_iff`: for `2a < log 2` **every prime term vanishes**, so the realization on
  `suppSpace a` is equivalent to the purely archimedean inequality `ArchPositivity a`.

`ArchPositivity a` is a named `Prop`, not proved here. Archimedean positivity on small support
is studied by Yoshida and by Connes–Consani (*Weil positivity and trace formula, the
archimedean place*, arXiv:2006.13771). Their results are stated with other normalizations
and side conditions and have not been matched to `ArchPositivity` in Lean.
-/

open Real MeasureTheory
open scoped CompactlySupported Convolution ContDiff

namespace WeilF1
open SpecZNeg2

/-! ### Realization on a subspace -/

/-- **Realization on `V`.** A linear `F1Square ℝ` with classes `Γ_g` (`g ∈ V`) orthogonal to both
rulings and `Γ_f · Γ_g = K(f ⋆ ǧ)`. -/
def RealizationOn (V : Submodule ℝ T) : Prop :=
  ∃ (S : F1Square ℝ) (_ : S.Linear) (Γ : V → S.Cl),
    (∀ g, S.pair (Γ g) S.F₁ = 0 ∧ S.pair (Γ g) S.F₂ = 0) ∧
    ∀ f g : V, S.pair (Γ f) (Γ g) = B f g

/-- The weak-Hodge space on `V × ℝ²`; `weilSpace` is the case `V = ⊤`. -/
noncomputable def weilSpaceOn (V : Submodule ℝ T) (hK : ∀ g : V, B g g ≤ 0) : WeakF1 ℝ where
  Cl := V × ℝ × ℝ
  zero := 0
  add := (· + ·)
  smul r v := r • v
  pair v w := B v.1 w.1 + (v.2.1 * w.2.2 + v.2.2 * w.2.1)
  pair_symm v w := by rw [B_symm]; ring
  pair_zero w := by simp [B_zero]
  pair_add u v w := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, B_add]; ring
  pair_smul r v w := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul, B_smul]; ring
  F₁ := (0, 1, 0)
  F₂ := (0, 0, 1)
  F11 := by simp [B_zero]
  F22 := by simp [B_zero]
  F12 := by simp [B_zero]
  hodge v h1 h2 := by
    simp only [Submodule.coe_zero, B_symm _ 0, B_zero] at h1 h2
    have ha : v.2.1 = 0 := by linarith
    have hb : v.2.2 = 0 := by linarith
    simp only [ha, hb]; linarith [hK v.1]

/-- **Realization on `V` ⇔ Weil positivity on `V`.** -/
theorem realizationOn_iff (V : Submodule ℝ T) : RealizationOn V ↔ ∀ g : V, B g g ≤ 0 :=
  ⟨fun ⟨_, L, Γ, horth, hΓ⟩ g => hΓ g g ▸ L.sq_nonpos (horth g).1 (horth g).2,
    fun hK => ⟨_, (weilSpaceOn V hK).toLinear, fun g => (g, 0, 0),
      fun g => ⟨by show B g 0 + _ = 0; simp [B_symm _ 0, B_zero],
        by show B g 0 + _ = 0; simp [B_symm _ 0, B_zero]⟩,
      fun f g => by show B f g + _ = _; simp⟩⟩

/-! ### The support filtration -/

/-- Test functions vanishing outside `[-a, a]`. -/
def suppSpace (a : ℝ) : Submodule ℝ T where
  carrier := {g | ∀ x, a < |x| → (g : C_c(ℝ, ℝ)) x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' x _ := rfl
  smul_mem' c g hg x hx := by simp [hg x hx]

theorem mem_suppSpace_of_bound (g : T) : ∃ a, g ∈ suppSpace a :=
  exists_bound (g : C_c(ℝ, ℝ)).hasCompactSupport

/-- `Realization` is the union of the filtration. -/
theorem realization_iff_forall_supp : Realization ↔ ∀ a, RealizationOn (suppSpace a) := by
  simp only [realization_iff, realizationOn_iff]
  refine ⟨fun h a g => h g, fun h g => ?_⟩
  obtain ⟨a, ha⟩ := mem_suppSpace_of_bound g
  exact h a ⟨g, ha⟩

/-- **RH ⇔ the realization on every support radius** (N3 + N4). -/
theorem riemannHypothesis_iff_forall_supp :
    RiemannHypothesis ↔ ∀ a, RealizationOn (suppSpace a) :=
  realization_iff_riemannHypothesis.symm.trans realization_iff_forall_supp

/-! ### Small support: only the archimedean place -/

/-- If `f, g` vanish outside `[-a, a]`, then `f ⋆ ǧ` vanishes outside `[-2a, 2a]`. -/
theorem conv_vanish {a : ℝ} {f g : ℝ → ℝ} (hf : ∀ x, a < |x| → f x = 0)
    (hg : ∀ x, a < |x| → g x = 0) : ∀ x, 2 * a < |x| → (f ⋆ fun x => g (-x)) x = 0 := by
  intro x hx
  rw [convolution_def]
  have e : (fun t => (ContinuousLinearMap.lsmul ℝ ℝ) (f t) (g (-(x - t)))) = fun _ => 0 := by
    funext t
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : a < |t|
    · rw [hf t ht, zero_mul]
    · rw [hg _ (by rw [neg_sub, abs_sub_comm]; linarith [abs_sub_abs_le_abs_sub x t]), mul_zero]
  rw [e, integral_zero]

/-- For `2a < log 2`, no prime contributes to `K(f ⋆ ǧ)` on `suppSpace a`. -/
theorem K_eq_weilArchimedean {a : ℝ} (ha : 2 * a < log 2) {f g : T}
    (hf : f ∈ suppSpace a) (hg : g ∈ suppSpace a) :
    B f g = weilArchimedean (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) := by
  have hR := conv_vanish hf hg
  have : ∀ p : Nat.Primes, weilNonArchimedean p
      (⇑(f : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) = 0 := fun p =>
    weilNonArchimedean_eq_zero p.2.one_lt hR (lt_of_lt_of_le ha
      (log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)))
  simp only [B, K, this, tsum_zero, add_zero]

/-- **Archimedean positivity on `[-a, a]`**: a named `Prop`, not proved here. -/
def ArchPositivity (a : ℝ) : Prop :=
  ∀ g : T, g ∈ suppSpace a →
    weilArchimedean (⇑(g : C_c(ℝ, ℝ)) ⋆ fun x => (g : C_c(ℝ, ℝ)) (-x)) ≤ 0

/-- **Local N6.** For `2a < log 2`, the realization on `suppSpace a` is equivalent to archimedean
positivity: no prime enters. -/
theorem local_realization_iff {a : ℝ} (ha : 2 * a < log 2) :
    RealizationOn (suppSpace a) ↔ ArchPositivity a := by
  rw [realizationOn_iff]
  exact ⟨fun h g hg => K_eq_weilArchimedean ha hg hg ▸ h ⟨g, hg⟩,
    fun h g => (K_eq_weilArchimedean ha g.2 g.2).symm ▸ h g g.2⟩

end WeilF1
