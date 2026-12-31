import ArakelovHodge.WeilGeometry
import ArakelovHodge.ShortSupport
import ArakelovHodge.CorrelationEnergy
import FleetWeilRH

/-!
# Shrinking tests exclude a finite diagonal representative

Only the small smooth probes, their moment identities and elementary correlation
facts are used from the imported library. No global sign input is required.
-/

open Real MeasureTheory
open scoped CompactlySupported ContDiff
open FleetWeilCriterion (auto auto_apply auto_vanish auto_contDiff hasCompactSupport_of_radius
  ft ft_auto ft_neg_half_I ft_half_I)
open FleetWeilCriterion.WeilRH (probe probe_smooth probe_vanish isTestFunction_probe
  ft_probe re_ft_bump_pos)

namespace WeilF1.Geometry
noncomputable section

/-- The autocorrelation preserves the two moments. -/
theorem auto_moments {f : ℝ → ℝ} {r : ℝ} (hf : Continuous f)
    (hs : ∀ x, r < |x| → f x = 0) (hm : WeilF1.IsTestFunction f) :
    WeilF1.IsTestFunction (auto f) := by
  constructor
  · have h := ft_neg_half_I (auto f)
    rw [ft_auto hf hs, ft_neg_half_I, hm.1, Complex.ofReal_zero, zero_mul] at h
    exact_mod_cast h.symm
  · have h := ft_half_I (auto f)
    rw [ft_auto hf hs, ft_half_I, hm.2, Complex.ofReal_zero, zero_mul] at h
    exact_mod_cast h.symm

/-- A probe has positive squared mass. Its transform at zero detects nonvanishing. -/
theorem probe_mass {r : ℝ} (hr : 0 < r) : 0 < auto (probe r hr) 0 := by
  have ht : ft (probe r hr) 0 ≠ 0 := by
    rw [ft_probe]
    apply mul_ne_zero (by norm_num)
    have h := re_ft_bump_pos hr (z := 0) (by simp)
    intro he
    rw [he] at h
    simp at h
  obtain ⟨x, hx⟩ : ∃ x, probe r hr x ≠ 0 := by
    by_contra! hall
    exact ht (by simp [ft, hall])
  have hf := (probe_smooth hr).continuous
  have hc := hasCompactSupport_of_radius (probe_vanish hr)
  rw [auto_apply]
  simp only [sub_zero]
  exact integral_pos_of_integrable_nonneg_ne_zero (hf.mul hf)
    ((hf.mul hf).integrable_of_hasCompactSupport hc.mul_right)
    (fun t => mul_self_nonneg _) (x := x) (mul_ne_zero hx hx)

private theorem small_radius (C : ℝ) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ 4*r ≤ 1 ∧ 4*r < log 2 ∧
      ShortSupport.threshold ≤ -log (4*r) ∧ C * (14*r) < 1 := by
  let m := min (min 1 (log 2)) (min (exp (-ShortSupport.threshold)) (1 / (C+1)))
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hm : 0 < m := by unfold m; positivity
  have h1 : m ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : m ≤ log 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : m ≤ exp (-ShortSupport.threshold) := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : m ≤ 1 / (C+1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨m / 28, by positivity, by linarith, by linarith, ?_, ?_⟩
  · have h := log_le_log (by positivity : 0 < 4 * (m/28))
      (show 4 * (m/28) ≤ exp (-ShortSupport.threshold) by linarith)
    rw [log_exp] at h
    linarith
  · rw [le_div_iff₀ (by linarith : 0 < C+1)] at h4
    linarith

/-- Comparing two successive correlations avoids any uniform derivative estimates
for the shrinking family. -/
theorem compare_auto {r : ℝ} (hr : 0 < r) (h1 : 4*r ≤ 1)
    (h2 : 4*r < log 2) (h3 : ShortSupport.threshold ≤ -log (4*r))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ x, r < |x| → f x = 0)
    (hp : 0 < auto f 0) :
    auto f 0 ≤ -K (auto f) ∧
    -K (auto (auto f)) ≤ 14*r * auto f 0 * (-K (auto f)) := by
  have hc := hasCompactSupport_of_radius hs
  have hv := auto_vanish hs
  have hw := auto_vanish hv
  have hH := auto_contDiff hc hf
  have hJ := auto_contDiff (hasCompactSupport_of_radius hv) hH
  have hD : ContDiff ℝ 1 (auto f) := hH.of_le (by exact_mod_cast le_top)
  have hE : ContDiff ℝ 1 (auto (auto f)) := hJ.of_le (by exact_mod_cast le_top)
  constructor
  · have hx := ShortSupport.estimate (by positivity : 0 < 4*r) h1 h2 h3 hD
      (Energy.peak hf.continuous hc) hp.le
      (fun x hx => hv x (by linarith))
    linarith
  · let L := 14*r * auto f 0
    let u : ℝ → ℝ := L • auto f + (-1 : ℝ) • auto (auto f)
    have hd : ContDiff ℝ 1 u := (hD.const_smul L).add (hE.const_smul (-1 : ℝ))
    have hu : ∀ x, u x ≤ u 0 := by
      intro x
      have hx := Energy.drop_bound hf.continuous hc hr hs hp hH.continuous x
      simp only [u, L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [hx]
    have hz : ∀ x, 4*r < |x| → u x = 0 := by
      intro x hx
      simp [u, hv x (by linarith), hw x (by linarith)]
    have hu0 : 0 ≤ u 0 := by
      have h := hu 2
      rwa [hz 2 (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)] at h
    have hk := ShortSupport.estimate (by positivity : 0 < 4*r) h1 h2 h3 hd hu hu0 hz
    have hku : K u = L * K (auto f) + (-1 : ℝ) * K (auto (auto f)) := by
      unfold u
      have cs : HasCompactSupport (L • auto f) :=
        hasCompactSupport_of_radius (A := 2*r) fun x hx => by simp [hv x hx]
      have ct : HasCompactSupport ((-1 : ℝ) • auto (auto f)) :=
        hasCompactSupport_of_radius (A := 2*(2*r)) fun x hx => by simp [hw x hx]
      rw [K_add (h := L • auto f) (h' := (-1 : ℝ) • auto (auto f))
        (hD.const_smul L) cs (hE.const_smul (-1 : ℝ)) ct, K_smul, K_smul]
    rw [hku] at hk
    unfold L at hk
    linarith only [hk, hu0]

theorem concentration : Concentration := by
  intro C hC
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := small_radius C hC
  let f := probe r hr
  have hd := probe_smooth hr
  have hs := probe_vanish hr
  have hm : WeilF1.IsTestFunction f := isTestFunction_probe hr
  have hp : 0 < auto f 0 := probe_mass hr
  have hc := hasCompactSupport_of_radius hs
  have ha := auto_contDiff hc hd
  let F : T := ⟨⟨⟨f, hd.continuous⟩, hc⟩, hd, hm⟩
  let H : T := ⟨⟨⟨auto f, ha.continuous⟩, hasCompactSupport_of_radius (auto_vanish hs)⟩,
    ha, auto_moments hd.continuous hs hm⟩
  refine ⟨F, H, rfl, ?_⟩
  change C * (-K (auto (auto f))) < K (auto f)^2
  obtain ⟨ha1, ha2⟩ := compare_auto hr h1 h2 h3 hd hs hp
  have hn : 0 < -K (auto f) := hp.trans_le ha1
  calc
    _ ≤ C * (14*r * auto f 0 * (-K (auto f))) := mul_le_mul_of_nonneg_left ha2 hC
    _ = C * (14*r) * (auto f 0 * (-K (auto f))) := by ring
    _ < 1 * (auto f 0 * (-K (auto f))) := mul_lt_mul_of_pos_right h4 (mul_pos hp hn)
    _ ≤ K (auto f)^2 := by linarith only [mul_le_mul_of_nonneg_right ha1 hn.le]

/-- No concentration, positivity or RH premise remains. The surface and
intersection inputs are still conditional. -/
theorem no_finite_diagonal {S : Surface} (G : Graphs S) (A : S.Sections)
    (I : Intersections G) :
    ¬ ∃ Δ, ∀ f, G.diagonal (G.cls f) = S.pair (G.cls f) Δ :=
  no_diagonal G A I concentration

end
end WeilF1.Geometry
