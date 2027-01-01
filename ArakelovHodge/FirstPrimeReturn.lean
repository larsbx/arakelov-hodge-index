import ArakelovHodge.JointResidual

/-!
# Isolating the first prime return on a bounded strip
-/

open Real Set MeasureTheory
namespace WeilF1.Geometry.Plane
noncomputable section

theorem mixed_overlap_support {a b : ℝ} {F G : Band} (hf : F ∈ strip a b)
    (hg : G ∈ strip a b) {x : ℝ} (hx : b < |x|) : convolution F G x = 0 := by
  rw [← overlap_eq F G 0, overlap]
  have he : (fun t => F.val 0 t * G.val (0 + x) t) = fun _ => 0 := by
    funext t
    rw [zero_add, entry G]
    by_cases ht : t ∈ Icc a (a+b)
    · have hu : t-x ∉ Icc a (a+b) := by
        intro hu
        apply (not_le.mpr hx)
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
      rw [hg _ hu, mul_zero]
    change row F t * row G (t-x) = 0
    rw [hf _ ht, zero_mul]
  rw [he, integral_zero]

/-- Below the first return, every finite-place contribution vanishes. -/
theorem primeSum_before_two {u : ℝ → ℝ} {b : ℝ} (hb : b < log 2)
    (hu : ∀ x, b < |x| → u x = 0) : (∑' p : Nat.Primes, weilNonArchimedean p u) = 0 := by
  have hz (p : Nat.Primes) : weilNonArchimedean p u = 0 :=
    weilNonArchimedean_eq_zero p.2.one_lt hu (hb.trans_le
      (log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)))
  simp [hz]

/-- Up to the next prime power, the only possible return is at ±log 2. -/
theorem primeSum_first {u : ℝ → ℝ} {b : ℝ} (hb : b < log 3)
    (hu : ∀ x, b < |x| → u x = 0) :
    (∑' p : Nat.Primes, weilNonArchimedean p u) =
      log 2 * exp (-(log 2) / 2) * (u (log 2) + u (-(log 2))) := by
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp (p : Nat.Primes) (ht : p ≠ two) : weilNonArchimedean p u = 0 := by
    have hne : (p : ℕ) ≠ 2 := fun h => ht (Subtype.ext h)
    have h3 : 3 ≤ (p : ℕ) := by have := p.2.two_le; omega
    exact weilNonArchimedean_eq_zero p.2.one_lt hu
      (hb.trans_le (log_le_log (by norm_num) (by exact_mod_cast h3)))
  rw [tsum_eq_single two hp]
  change weilNonArchimedean 2 u = _
  rw [weilNonArchimedean_eq]
  have h4 : log 3 < 2 * log 2 := by linarith [log_three_lt_d9, log_two_gt_d9]
  have hm (m : ℕ) (hne : m ≠ 0) : naTerm 2 u m = 0 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne)
    apply naTerm_eq_zero (by norm_num) hu
    change b < ((m : ℝ) + 1) * log (2 : ℝ)
    exact hb.trans (h4.trans_le (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm1) (log_pos (by norm_num : (1:ℝ) < 2)).le]))
  rw [tsum_eq_single 0 hm]
  simp only [naTerm, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_mul, neg_mul, mul_assoc]

def firstResponse (G : Band) (t : ℝ) : ℝ :=
  (log 2 * exp (-(log 2) / 2)) * (row G (t - log 2) + row G (t + log 2))

theorem firstResponse_continuous (G : Band) : Continuous (firstResponse G) := by
  unfold firstResponse
  exact (((smooth G).continuous.comp (continuous_id.sub continuous_const)).add
    ((smooth G).continuous.comp (continuous_id.add continuous_const))).const_mul _

/-- The full mixed prime contribution is a two-shift response in this range. -/
theorem primeSum_first_response {a b : ℝ} {F G : Band} (hf : F ∈ strip a b)
    (hg : G ∈ strip a b) (hb : b < log 3) :
    (∑' p : Nat.Primes, weilNonArchimedean p (convolution F G)) =
      ∫ t, row F t * firstResponse G t := by
  rw [primeSum_first hb (fun _ h => mixed_overlap_support hf hg h)]
  have h (x : ℝ) : convolution F G x = ∫ t, row F t * row G (t-x) := by
    rw [← overlap_eq F G 0]
    change (∫ t, row F t * G.val (0 + x) t) = _
    simp only [zero_add, entry G]
  rw [h (log 2), h (-(log 2))]
  simp_rw [firstResponse, sub_neg_eq_add,
    show ∀ t, row F t * (log 2 * exp (-(log 2) / 2) *
        (row G (t - log 2) + row G (t + log 2))) =
        (log 2 * exp (-(log 2) / 2)) *
          (row F t * row G (t - log 2) + row F t * row G (t + log 2)) from fun _ => by ring]
  have hi (x : ℝ) : Integrable (fun t => row F t * row G (t-x)) := by
    have hi := overlap_integrable F G x
    change Integrable (fun t => row F t * G.val x t) at hi
    simpa only [entry G] using hi
  rw [integral_const_mul, integral_add (hi _) (by simpa only [sub_neg_eq_add] using hi (-(log 2)))]

/-- Inside the strip, only two edge intervals can carry the response. -/
theorem firstResponse_interior_zero {a b t : ℝ} {G : Band} (hg : G ∈ strip a b)
    (ht₁ : a+b-log 2 < t) (ht₂ : t < a+log 2) : firstResponse G t = 0 := by
  rw [firstResponse, hg _ (fun h => by linarith [h.1]), hg _ (fun h => by linarith [h.2])]
  ring

/-- The actual mixed prime term has a mass residual across the first return. -/
theorem primeSum_first_residual {a b : ℝ} {F G : Band} (hf : F ∈ strip a b)
    (hg : G ∈ strip a b) (hb : b < log 3) :
    (∑' p : Nat.Primes, weilNonArchimedean p (convolution F G))^2 ≤
      mass F * (∫ t in Icc a (a+b), (firstResponse G t)^2) := by
  rw [primeSum_first_response hf hg hb]
  exact mass_response hf (firstResponse_continuous G)

end
end WeilF1.Geometry.Plane
