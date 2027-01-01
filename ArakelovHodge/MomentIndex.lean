import ArakelovHodge.PolynomialMinorant
import ArakelovHodge.BandMoments

/-!
# Coercivity on a finite-codimensional subspace of each strip

The strip can be anywhere and arbitrarily wide. Its width alone
determines how many ordinary moments are used.
-/

open Real Set MeasureTheory Polynomial
open FleetWeilCriterion (auto)
namespace WeilF1.Geometry.Plane
noncomputable section

private theorem drop_le {b : ℝ} {p : ℝ[X]} (hp : Below b p)
    {u : ℝ → ℝ} (hu : ∀ x, u x ≤ u 0) (h0 : 0 ≤ u 0)
    {x : ℝ} (hx : x ∈ Ioc 0 b) :
    u 0 * (p.eval x + p.eval (-x)) - (u x * p.eval x + u (-x) * p.eval (-x)) ≤
      u 0 * ShortSupport.envelope x - archTerm u x := by
  have h := ShortSupport.upper (u := fun _ => u 0) (fun _ => le_rfl) h0 hx.1
  have h₁ := mul_le_mul_of_nonneg_left (hp x hx).1 (sub_nonneg.mpr (hu x))
  have h₂ := mul_le_mul_of_nonneg_left (hp x hx).2 (sub_nonneg.mpr (hu (-x)))
  unfold archTerm at *
  simp only [div_eq_mul_inv] at h h₁ h₂ ⊢
  linarith only [h, h₁, h₂]

private theorem fold {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hc : Continuous f) (hv : ∀ t, b < |t| → f t = 0) :
    (∫ x in Ioc 0 b, f x + f (-x)) = ∫ x, f x := by
  have he : (∫ x in Icc (-b) b, f x) = ∫ x, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hv x (lt_of_not_ge (fun h => hx (abs_le.mp h)))
  have hn : Continuous (fun x : ℝ => f (-x)) := hc.comp continuous_neg
  rw [← he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (hn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg f, neg_zero, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

theorem arch_minorant {b : ℝ} (hb : 0 < b) {p : ℝ[X]} (hp : Below b p)
    {u : ℝ → ℝ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hu : ∀ x, u x ≤ u 0) (h0 : 0 ≤ u 0) (hv : ∀ t, b < |t| → u t = 0) :
    weilArchimedean u ≤
      (log (4 * π) + eulerMascheroniConstant + (∫ x in Ioi (0 : ℝ), ShortSupport.envelope x) -
        weightIntegral b p) * u 0 + ∫ x, u x * p.eval x := by
  let d := fun x => u 0 * ShortSupport.envelope x - archTerm u x
  let f := fun x => u x * p.eval x
  have hf : Continuous f := hd.continuous.mul p.continuous
  have hi := archTerm_integrableOn hd hc
  have he := ShortSupport.envelope_int.const_mul (u 0)
  have di : IntegrableOn d (Ioi 0) := he.sub hi
  have ds : Ioc 0 b ⊆ Ioi 0 := fun _ h => h.1
  have dn : 0 ≤ᵐ[volume.restrict (Ioi 0)] d :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun _ hx =>
      sub_nonneg.mpr (ShortSupport.upper hu h0 hx))
  have ip : IntegrableOn (fun x => p.eval x + p.eval (-x)) (Ioc 0 b) :=
    (p.continuous.add (p.continuous.comp continuous_neg)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have ij : IntegrableOn (fun x => f x + f (-x)) (Ioc 0 b) :=
    (hf.add (hf.comp continuous_neg)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h : (∫ x in Ioc 0 b, u 0 * (p.eval x + p.eval (-x)) - (f x + f (-x))) ≤
      ∫ x in Ioi 0, d x := by
    apply le_trans _ (setIntegral_mono_set di dn (Filter.Eventually.of_forall ds))
    exact setIntegral_mono_on ((ip.const_mul _).sub ij) (di.mono_set ds)
      measurableSet_Ioc (fun _ hx => drop_le hp hu h0 hx)
  unfold d at h
  rw [integral_sub (ip.const_mul _) ij, integral_const_mul, fold hb hf
    (fun t ht => by simp [f, hv t ht]), integral_sub he hi, integral_const_mul] at h
  unfold f at h
  rw [weilArchimedean_eq, weightIntegral]
  linarith only [h]

/-- The correction depends on finitely many moments even when F is arbitrary. -/
theorem corrected_index {a b : ℝ} (hb : 0 < b) {p : ℝ[X]} (hp : Below b p)
    (hw : charge b ≤ weightIntegral b p) {F : Band} (hf : F ∈ strip a b) :
    mass F ≤ defect F + polyPair p F F := by
  have hv := overlap_support hf
  have ha := arch_minorant hb hp (u := auto (row F)) (composed F F).property.1
    (composed F F).property.2 (Energy.peak (smooth F).continuous (compact F)) (mass_nonneg F) hv
  have hm := moment_wide hb F hv
  have hn := prime_bound F hv
  have ht := mul_le_mul_of_nonneg_right hw (mass_nonneg F)
  unfold charge at ht
  unfold defect
  rw [intersection_eq]
  change mass F ≤ 2 * forward F * backward F - (weilArchimedean (auto (row F)) +
    ∑' p : Nat.Primes, weilNonArchimedean p (auto (row F))) + ∫ x, auto (row F) x * p.eval x
  unfold mass at *
  linarith only [ha, hm, hn, ht]

def high (a b : ℝ) (n : ℕ) : Submodule ℝ Band := strip a b ⊓ LinearMap.ker (momentsMap n)

def Coercive (V : Submodule ℝ Band) : Prop := ∀ F ∈ V, mass F ≤ defect F

theorem high_index {b : ℝ} (hb : 0 < b) : ∃ n : ℕ, ∀ a : ℝ, Coercive (high a b n) := by
  obtain ⟨p, hp, hw⟩ := large_minorant hb (charge b)
  refine ⟨p.natDegree+1, fun a F hf => ?_⟩
  have hh := corrected_index hb hp hw (a := a) (F := F) hf.1
  rw [polyPair_vanish (LinearMap.mem_ker.mp hf.2) p (Nat.lt_succ_self _), add_zero] at hh
  exact hh

theorem Coercive.mixed {V : Submodule ℝ Band} (h : Coercive V)
    {A B : Band} (ha : A ∈ V) (hb : B ∈ V) :
    interaction A B ^ 2 ≤ defect A * defect B := by
  have hh := discrim_le_zero (a := defect A) (b := 2 * interaction A B) (c := defect B)
    (fun t => (quadratic A B t) ▸ (mass_nonneg _).trans
      (h _ (V.add_mem (V.smul_mem t ha) hb)))
  unfold discrim at hh
  linarith only [hh]

theorem high_sections {b : ℝ} (hb : 0 < b) {m : ℕ} (x : Fin m → ℝ) :
    ∃ n : ℕ, ∀ a : ℝ, ∃ S : (Ruling.subsurface (high a b n)).Sections,
      ∀ D, S.h D = Ruling.h x (Ruling.embed D) := by
  obtain ⟨n, h⟩ := high_index hb
  exact ⟨n, fun a => ⟨Ruling.subSections x _ (fun F hf => (mass_nonneg F).trans (h a F hf)),
    fun _ => rfl⟩⟩

end
end WeilF1.Geometry.Plane
