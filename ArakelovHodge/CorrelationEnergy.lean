import FleetWeilConvolution

/-!
# Autocorrelation and translation energy

With H = auto f and J = auto H, compare the drops J(0)-J(x) and H(0)-H(x).
The factor in the estimate is proportional to the support radius of f.
-/

open MeasureTheory Set FleetWeilCriterion
namespace WeilF1.Energy
noncomputable section

def gap (f : ℝ → ℝ) (x t : ℝ) := (f t - f (t - x)) ^ 2

variable {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)

include hf hc in
private theorem cross_int (x : ℝ) : Integrable (fun t => f t * f (t - x)) :=
  (hf.mul (hf.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
    hc.mul_right

include hf hc in
theorem gap_integral (x : ℝ) :
    Integrable (gap f x) ∧ (∫ t, gap f x t) = 2 * (auto f 0 - auto f x) := by
  have hi : Integrable (fun t => f t * f t) :=
    (hf.mul hf).integrable_of_hasCompactSupport hc.mul_right
  have hj := hi.comp_sub_right x
  have hk := (cross_int hf hc x).const_mul 2
  have eq : gap f x = fun t =>
      (f t * f t + f (t - x) * f (t - x)) - 2 * (f t * f (t - x)) := by
    funext t; unfold gap; ring
  rw [eq]
  refine ⟨(hi.add hj).sub hk, ?_⟩
  have hij : Integrable (fun t => f t * f t + f (t - x) * f (t - x)) := hi.add hj
  rw [integral_sub hij hk, integral_add hi hj, integral_const_mul,
    integral_sub_right_eq_self (fun t => f t * f t) x, auto_apply, auto_apply]
  simp only [sub_zero]
  ring

include hf hc in
theorem peak (x : ℝ) : auto f x ≤ auto f 0 := by
  have h : 0 ≤ ∫ t, gap f x t := integral_nonneg fun t => sq_nonneg _
  rw [(gap_integral hf hc x).2] at h
  linarith

/-- Cauchy–Schwarz in the form needed for the translated difference. -/
private theorem cs {g : ℝ → ℝ} (hff : Integrable (fun t => f t * f t))
    (hgg : Integrable (fun t => (g t)^2)) (hfg : Integrable (fun t => f t * g t))
    (hp : 0 < ∫ t, f t * f t) :
    (∫ t, f t * g t)^2 ≤ (∫ t, f t * f t) * (∫ t, (g t)^2) := by
  let a := ∫ t, f t * g t
  let b := ∫ t, f t * f t
  have key : (∫ t, (2*a*b) * (f t * g t)) ≤
      ∫ t, a^2 * (f t * f t) + b^2 * (g t)^2 := by
    apply integral_mono (hfg.const_mul _) ((hff.const_mul _).add (hgg.const_mul _))
    intro t
    dsimp
    nlinarith only [sq_nonneg (a * f t - b * g t)]
  rw [integral_add (hff.const_mul _) (hgg.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at key
  apply le_of_mul_le_mul_left _ hp
  dsimp [a, b] at key
  linarith only [key]

include hf hc in
theorem gap_pointwise (hp : 0 < auto f 0) (x t : ℝ) :
    gap (auto f) x t ≤ auto f 0 * (2 * (auto f 0 - auto f x)) := by
  let g := fun s => f (s - (t - x)) - f (s - t)
  have eg : (fun s => (g s)^2) = fun s => gap f x (s - (t - x)) := by
    funext s; unfold g gap; rw [show s - (t - x) - x = s - t by ring]
  have ig : Integrable (fun s => (g s)^2) := by
    rw [eg]; exact (gap_integral hf hc x).1.comp_sub_right _
  have eg' : (∫ s, (g s)^2) = 2 * (auto f 0 - auto f x) := by
    rw [eg, integral_sub_right_eq_self (gap f x), (gap_integral hf hc x).2]
  have efg : (fun s => f s * g s) =
      fun s => f s * f (s - (t - x)) - f s * f (s - t) := by
    funext s; exact mul_sub _ _ _
  have ifg : Integrable (fun s => f s * g s) := by
    rw [efg]; exact (cross_int hf hc _).sub (cross_int hf hc _)
  have efg' : (∫ s, f s * g s) = auto f (t - x) - auto f t := by
    rw [efg, integral_sub (cross_int hf hc _) (cross_int hf hc _), auto_apply, auto_apply]
  have ef : (∫ s, f s * f s) = auto f 0 := by simp [auto_apply]
  have key := cs ((hf.mul hf).integrable_of_hasCompactSupport hc.mul_right)
    ig ifg (ef.symm ▸ hp)
  rw [eg', efg', ef, sub_sq_comm] at key
  exact key

include hf hc in
/-- One fixed interval covers both translates for |x| ≤ 5r. At x = 5r
both correlations vanish, so the endpoint also bounds every larger shift. -/
theorem drop_bound {r : ℝ} (hr : 0 < r) (hs : ∀ x, r < |x| → f x = 0)
    (hp : 0 < auto f 0) (hH : Continuous (auto f)) (x : ℝ) :
    auto (auto f) 0 - auto (auto f) x ≤ 14*r * auto f 0 * (auto f 0 - auto f x) := by
  have hv := auto_vanish hs
  have short (y : ℝ) (hy : |y| ≤ 5*r) :
      auto (auto f) 0 - auto (auto f) y ≤ 14*r * auto f 0 * (auto f 0 - auto f y) := by
    let s := Icc (-(7*r)) (7*r)
    have he := gap_integral hH (hasCompactSupport_of_radius hv) y
    have eq : (∫ t in s, gap (auto f) y t) = ∫ t, gap (auto f) y t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have ht' : 7*r < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
      have hu : 2*r < |t-y| := by linarith [abs_sub_abs_le_abs_sub t y]
      simp [gap, hv t (by linarith), hv _ hu]
    let c := auto f 0 * (2 * (auto f 0 - auto f y))
    have le : (∫ t in s, gap (auto f) y t) ≤ ∫ _ in s, c :=
      setIntegral_mono_on he.1.integrableOn (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        measurableSet_Icc (fun t _ => gap_pointwise hf hc hp y t)
    rw [eq, he.2, setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -(7*r) ≤ 7*r),
      smul_eq_mul] at le
    unfold c at le
    linarith only [le]
  rcases le_or_gt |x| (5*r) with hx | hx
  · exact short x hx
  have h := short (5*r) (by rw [abs_of_pos (by positivity)])
  have hy : 2*r < |5*r| := by rw [abs_of_pos (by positivity)]; linarith
  have hz : 2*(2*r) < |5*r| := by rw [abs_of_pos (by positivity)]; linarith
  rw [auto_vanish hv _ hz, hv _ hy] at h
  rw [auto_vanish hv x (by linarith), hv x (by linarith)]
  exact h

end
end WeilF1.Energy
