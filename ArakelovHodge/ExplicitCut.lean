import ArakelovHodge.MomentDimension

/-!
# A degree bound by polynomial iteration

At distance x from zero, the normalized value u = (x/b) sₙ(x)
stays in [0,1] and grows by at least 4/3 until it reaches 1/2.
-/

open Real Set MeasureTheory Polynomial
namespace WeilF1.Geometry.Plane
noncomputable section

def iterateCut (b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 =>
    let p := iterateCut b n
    p * (C 3 - (X * C b⁻¹ * p)^2) * C (1/2)

theorem iterate_degree (b : ℝ) (n : ℕ) :
    (iterateCut b n).natDegree + 1 ≤ 3^n := by
  induction n with
  | zero => simp [iterateCut]
  | succ n ih =>
    let p := iterateCut b n
    have h : (X * C b⁻¹ * p).natDegree ≤ 1 + p.natDegree := by
      apply natDegree_mul_le.trans
      apply Nat.add_le_add_right
      exact (natDegree_mul_le (p := (X : ℝ[X])) (q := C b⁻¹)).trans (by simp)
    have ht : (C 3 - (X * C b⁻¹ * p)^2).natDegree ≤ 2 * (1 + p.natDegree) := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h))
    rw [iterateCut, pow_succ]
    have hh : (p * (C 3 - (X * C b⁻¹ * p)^2) * C (1/2)).natDegree ≤
        p.natDegree + 2 * (1 + p.natDegree) + 0 :=
      natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add_left ht _)) (by simp))
    change p.natDegree + 1 ≤ _ at ih
    exact (Nat.add_le_add_right hh 1).trans (by omega)

private theorem iterate_bounds {b x : ℝ} (hx : x ∈ Ioc 0 b) (n : ℕ) :
    let u := x / b * (iterateCut b n).eval x
    min (1/2) (x / b * (4/3)^n) ≤ u ∧ u ≤ 1 ∧
      (iterateCut b n).eval (-x) = (iterateCut b n).eval x := by
  have hp := hx.1.trans_le hx.2
  have hq := div_pos hx.1 hp
  induction n with
  | zero =>
    simp only [iterateCut, eval_one, mul_one, pow_zero]
    exact ⟨min_le_right _ _, (div_le_one hp).mpr hx.2, trivial⟩
  | succ n ih =>
    let u := x / b * (iterateCut b n).eval x
    have hlo : min (1/2) (x / b * (4/3)^n) ≤ u := ih.1
    have hhi : u ≤ 1 := ih.2.1
    have hu : 0 ≤ u := le_trans (by positivity) hlo
    have he : x / b * (iterateCut b (n+1)).eval x = u * (3-u^2)/2 := by
      simp only [iterateCut, eval_mul, eval_sub, eval_pow, eval_C, eval_X, u, div_eq_mul_inv]
      ring
    dsimp only
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · have hmono : u ≤ u * (3-u^2)/2 := by
        nlinarith only [mul_nonneg hu (sub_nonneg.mpr (pow_le_one₀ hu hhi (n := 2)))]
      rcases le_or_gt (1/2) u with h | h
      · exact (min_le_left _ _).trans (h.trans hmono)
      have hsmall := (min_le_iff.mp hlo).resolve_left (not_le.mpr h)
      apply (min_le_right _ _).trans
      rw [pow_succ]
      nlinarith only [hsmall, hu, mul_nonneg hu (show 0 ≤ 1/4-u^2 by nlinarith)]
    · nlinarith only [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ u+2 by linarith)]
    · simp only [iterateCut, eval_mul, eval_sub, eval_pow, eval_C, eval_X, ih.2.2]
      ring

def minor (b : ℝ) (n : ℕ) := C (1 / (2 * exp b) / b) * iterateCut b n

private theorem minor_bound {b x : ℝ} (hx : x ∈ Ioc 0 b) (n : ℕ) :
    let p := minor b n
    p.eval (-x) = p.eval x ∧ 0 ≤ p.eval x ∧ p.eval x ≤ (1 / (2 * exp b)) / x ∧
      (b / (4/3)^n ≤ x → (1 / (2 * exp b)) * x⁻¹ ≤ p.eval x + p.eval (-x)) := by
  have hp := hx.1.trans_le hx.2
  have hx0 := hx.1
  have hi := iterate_bounds hx n
  let u := x / b * (iterateCut b n).eval x
  let c := 1 / (2 * exp b)
  have hc : 0 < c := by unfold c; positivity
  have he : (minor b n).eval x = c / x * u := by
    simp only [minor, eval_mul, eval_C, u, c]
    field_simp
  have hn : (minor b n).eval (-x) = (minor b n).eval x := by
    simp only [minor, eval_mul, eval_C, hi.2.2]
  dsimp only
  rw [hn, he]
  have hu : 0 ≤ u := le_trans (by positivity) hi.1
  refine ⟨rfl, by positivity, mul_le_of_le_one_right (by positivity) hi.2.1, ?_⟩
  intro h
  have hl : 1 ≤ x / b * (4/3)^n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, one_mul]
    exact (div_le_iff₀ (by positivity)).mp h
  have hu' : 1/2 ≤ u := (le_min le_rfl (by linarith : (1:ℝ)/2 ≤ x/b * (4/3)^n)).trans hi.1
  change c * x⁻¹ ≤ _
  rw [← div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hu' (div_pos hc hx0).le]

theorem minor_below (b : ℝ) (n : ℕ) : Below b (minor b n) := by
  intro x hx
  have h := minor_bound hx n
  rw [h.1]
  exact ⟨h.2.2.1.trans (inverse_le hx), h.2.2.1.trans (inverse_le hx)⟩

theorem minor_weight {b : ℝ} (hb : 0 < b) (n : ℕ) :
    1 / (2 * exp b) * (n * log (4/3)) ≤ weightIntegral b (minor b n) := by
  let r := b / (4/3)^n
  have hr : 0 < r := by unfold r; positivity
  have hrb : r ≤ b := div_le_self hb.le (one_le_pow₀ (by norm_num))
  let c := 1 / (2 * exp b)
  let p := minor b n
  have hi : IntegrableOn (fun x => p.eval x + p.eval (-x)) (Ioc 0 b) :=
    (p.continuous.add (p.continuous.comp continuous_neg)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hs : Ioc r b ⊆ Ioc 0 b := fun _ h => ⟨hr.trans h.1, h.2⟩
  have hj : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc r b) :=
    (continuousOn_id.inv₀ (fun _ hx => (hr.trans_le hx.1).ne') :
      ContinuousOn (fun x : ℝ => x⁻¹) (Icc r b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ = ∫ x in Ioc r b, c * x⁻¹ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hrb,
        integral_inv_of_pos hr hb, show b / r = (4/3)^n by unfold r; field_simp, log_pow]
    _ ≤ ∫ x in Ioc r b, p.eval x + p.eval (-x) :=
      setIntegral_mono_on (hj.const_mul _) (hi.mono_set hs) measurableSet_Ioc
        fun _ hx => (minor_bound (hs hx) n).2.2.2 hx.1.le
    _ ≤ _ := by
      apply setIntegral_mono_set hi _ (Filter.Eventually.of_forall hs)
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro x hx
      have h := minor_bound hx n
      exact add_nonneg h.2.1 (h.1.symm ▸ h.2.1 : 0 ≤ (minor b n).eval (-x))

def steps (b : ℝ) : ℕ := ⌈charge b / (1 / (2 * exp b) * log (4/3))⌉₊

def explicitCut {b : ℝ} (hb : 0 < b) : Cut b where
  pos := hb
  poly := minor b (steps b)
  below := minor_below _ _
  large := by
    apply le_trans _ (minor_weight hb (steps b))
    have hp := log_pos (by norm_num : (1:ℝ) < 4/3)
    have h := (div_le_iff₀ (by positivity : 0 < 1 / (2 * exp b) * log (4/3))).mp
      (Nat.le_ceil (charge b / (1 / (2 * exp b) * log (4/3))))
    unfold steps
    linarith only [h]

theorem explicit_size {b : ℝ} (hb : 0 < b) : (explicitCut hb).size ≤ 3 ^ steps b := by
  change (C _ * iterateCut b (steps b)).natDegree + 1 ≤ _
  exact (Nat.add_le_add_right (natDegree_mul_le.trans (by simp : _ ≤
    (iterateCut b (steps b)).natDegree)) 1).trans (iterate_degree _ _)

end
end WeilF1.Geometry.Plane
