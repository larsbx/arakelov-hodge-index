import ArakelovHodge.ReturnTests

open WeilF1 WeilF1.Geometry Real Filter Topology MeasureTheory

-- Losing the contact cannot be repaired by picking a different finite limit.
example : ∃ f g : T, ∀ L : ℝ, ¬ Tendsto (cutoff (bulk f g) 0) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨f, g, h⟩ := missing_contact
  rw [bulk_on f g rationalLog_zero] at h
  exact ⟨f, g, h⟩

-- The tagged coefficient vanishes almost everywhere, yet supplies both returns.
example (f g : T) (p : Nat.Primes) (m : ℕ) :
    let x := ((m : ℝ) + 1) * log (p : ℕ)
    tagged f g =ᵐ[volume] 0 ∧ tagged f g x = product f g x ∧
      tagged f g (-x) = product f g (-x) := by
  have hx := rationalLog_return p m
  exact ⟨tangent_ae_zero _ _, tagged_eq f g hx, tagged_eq f g (rationalLog_neg hx)⟩

-- Opposite signs at reciprocal points still fail on mixed pairs.
example (p : Nat.Primes) (m : ℕ) :
    let x := ((m : ℝ) + 1) * log (p : ℕ)
    ∃ f g : T, tagged f g x ≠ tagged f g (-x) := by
  let x := ((m : ℝ) + 1) * log (p : ℕ)
  have hl : 0 < log (p : ℕ) := log_pos (by exact_mod_cast p.prop.one_lt)
  have hp : 0 < x := by unfold x; positivity
  obtain ⟨f, g, h, hv⟩ := localized x (x / 2) (by positivity)
  have hn := hv (-x) (by rw [abs_of_neg (by linarith : -x - x < 0)]; linarith)
  have hx := rationalLog_return p m
  refine ⟨f, g, ?_⟩
  change tagged f g x ≠ tagged f g (-x)
  rw [tagged_eq f g hx, tagged_eq f g (rationalLog_neg hx), product, weight_conv]
  change exp (-x / 2) * corr f g x ≠ exp (- -x / 2) * corr f g (-x)
  rw [hn, mul_zero]
  exact (mul_pos (exp_pos _) h).ne'

-- The regularization remains subject to the obstruction proved in #10.
example {S : Surface} (G : Graphs S) (A : S.Sections) (hd : Descends G)
    (hc : CutoffComparison G) :
    ¬ ∃ Δ, ∀ f, evaluation G (G.cls f) = S.pair (G.cls f) Δ :=
  no_finite_diagonal (regularize G) A (regularized_intersections G hd hc)

-- Even allowing arbitrary value weights, a nonzero derivative coefficient
-- must be detected by some mixed pair.
example (d e : samples → ℝ) (a : samples) (ha : e a ≠ 0) :
    ∃ f g : T, (∑' x : samples, jet d e f g x) ≠ 0 := by
  by_contra! h
  exact ha (jet_rigidity d e h a).2
