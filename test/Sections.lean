import ArakelovHodge.BandGluing
import ArakelovHodge.BandClusters

open Real MeasureTheory
open WeilF1 WeilF1.Geometry WeilF1.Geometry.Plane
open FleetWeilCriterion (auto auto_apply)

-- The section spaces have a genuine restriction with a lift of every slice.
example {m : ℕ} (x : Fin m → ℝ) (D : Classes) (s : Ruling.H0 x D) :
    ∃ t : Ruling.H0 x D, Ruling.cut x D t = Ruling.cut x D s ∧ t.2 = 0 :=
  ⟨(s.1, 0), rfl, rfl⟩

-- The submodule includes all boundary degrees, including opposite signs.
example {R : ℝ} (hr : Narrow R) (a d : ℝ) (F : ↥(strip a R)) :
    pairing (F.val, d, -d) (F.val, d, -d) ≤ 0 := by
  apply Ruling.strip_hodge a hr (F, d, -d)
  rw [Ruling.degree]
  exact add_neg_cancel d

-- A global section theory would have to pass every mixed minor.
example (A : surface.Sections) {R : ℝ} (hr : Narrow R) : ExtensionBound R :=
  (sections_iff_extension hr).mp ⟨A⟩

-- A full interval cannot meet the gap condition just by subdivision.
example {a b r L : ℝ} (hr : 0 < r) (hl : r < L) :
    ¬ Separated (Set.Icc a (a+L)) b r L := by
  intro hs
  have h := (hs (a+L) ⟨by linarith, le_rfl⟩ a ⟨le_rfl, by linarith⟩).2
  rw [add_sub_cancel_left, abs_of_pos (hr.trans hl)] at h
  exact h.elim (not_le.mpr hl) (lt_irrefl _)

-- At every actual deck shift we can see a positive overlap and a strict
-- index estimate on the same band. No zero-moment filter is used.
example (p : Nat.Primes) (j : ℕ) :
    ∃ F : Band, 0 < sheetMass p 0 0 (shift p j) F F ∧
      0 < forward F ∧ 0 < backward F ∧ 0 < defect F := by
  classical
  let x := shift p j
  obtain ⟨ε, hε, hs⟩ := finite_neighbourhood {0, x}
  let u : ContDiffBump (0 : ℝ) := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  let v : ContDiffBump x := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  let f := fun t => u t + v t
  have hf : ContDiff ℝ 1 f := u.contDiff.add v.contDiff
  have hc : HasCompactSupport f := u.hasCompactSupport.add v.hasCompactSupport
  have h₀ : 0 < f 0 := by
    unfold f
    rw [u.one_of_mem_closedBall (Metric.mem_closedBall_self u.rIn_pos.le)]
    exact add_pos_of_pos_of_nonneg one_pos v.nonneg
  have hx : 0 < f x := by
    unfold f
    rw [v.one_of_mem_closedBall (Metric.mem_closedBall_self v.rIn_pos.le)]
    exact add_pos_of_nonneg_of_pos u.nonneg one_pos
  have hn (t : ℝ) : 0 ≤ f t := add_nonneg u.nonneg v.nonneg
  let c : Coeff := ⟨f, hf, hc⟩
  let F := smear c
  have he : row F = f := row_smear c
  have hF : F ∈ supported (neighbourhood {0,x} ε) := by
    intro t ht
    rw [he]
    have hu : ε < |t-0| := lt_of_not_ge (fun h => ht ⟨0, by simp, h⟩)
    have hv : ε < |t-x| := lt_of_not_ge (fun h => ht ⟨x, by simp, h⟩)
    rw [← Real.dist_eq] at hu hv
    unfold f
    rw [u.zero_of_le_dist hu.le, v.zero_of_le_dist hv.le, zero_add]
  have pos (g : ℝ → ℝ) (hg : Continuous g) (hp : ∀ t, 0 ≤ g t) (t : ℝ)
      (ht : 0 < f t) (ht' : 0 < g t) : 0 < ∫ y, f y * g y :=
    integral_pos_of_integrable_nonneg_ne_zero (hf.continuous.mul hg)
      ((hf.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right)
      (fun y => mul_nonneg (hn y) (hp y)) (x := t) (mul_pos ht ht').ne'
  refine ⟨F, ?_, ?_, ?_, lt_of_lt_of_le ?_ (hs F hF)⟩
  · rw [sheetMass_eq]
    apply mul_pos (period_pos p)
    change 0 < auto (row F) x
    rw [he, auto_apply]
    exact pos (fun t => f (t-x)) (hf.continuous.comp (continuous_id.sub continuous_const))
      (fun _ => hn _) x hx (by simpa using h₀)
  · change 0 < ∫ t, row F t * (exp (-t/2) * exp t)
    rw [he]
    refine pos _ (by fun_prop) ?_ 0 h₀ ?_
    · intro t; positivity
    · positivity
  · change 0 < ∫ t, row F t * exp (-t/2)
    rw [he]
    refine pos _ (by fun_prop) ?_ 0 h₀ ?_
    · intro t; positivity
    · positivity
  · simp only [mass, he, auto_apply, sub_zero]
    exact pos f hf.continuous hn 0 h₀ h₀
