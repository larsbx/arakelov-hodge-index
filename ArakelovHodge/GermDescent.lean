import ArakelovHodge.TropicalGerm
import ArakelovHodge.Diagonal

/-!
# N6. Descent through local tropical divisor equivalence

Take the contact at every positive rational scale, combining the two
orientations in centred coordinates. Local equations may differ by affine
germs. Neither the kernel nor an intersection value enters this relation.
-/

open Real Set Filter Topology
namespace WeilF1.Geometry.Germ
noncomputable section

def ratio (n m : ℕ) := log ((m : ℝ) / n)

def ratios : Set ℝ := {x | ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ ratio n m = x}

theorem ratios_dense : Dense ratios := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨q, ha, hb⟩ := exists_rat_btwn (exp_lt_exp.mpr hab)
  have hp := (exp_pos a).trans ha
  have hq : 0 < q := by exact_mod_cast hp
  have hn := q.den_pos
  have hm : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨log (q : ℝ), ⟨q.den, q.num.toNat, hn, by omega, ?_⟩,
    (lt_log_iff_exp_lt hp).mpr ha, (log_lt_iff_lt_exp hp).mpr hb⟩
  have e : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm.le
  rw [ratio, e, Rat.cast_def]

def folded (h : Coeff) (x : ℝ) := h.val x + h.val (-x)

theorem continuous_folded (h : Coeff) : Continuous (folded h) :=
  h.property.1.continuous.add (h.property.1.continuous.comp continuous_neg)

/-- Symmetrized real cycle coefficient times the normalized binomial.
The scalar multiplication takes place after passing to exponents. -/
def chart (h : Coeff) (n m : ℕ) (t : ℝ) :=
  folded h (ratio n m) * (fan (ratio n m) n m t / m)

theorem chart_order (h : Coeff) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    HasOrder (chart h n m) (folded h (ratio n m)) := by
  have he : exp (ratio n m) * n = m := by
    rw [ratio, exp_log (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hc := fan_hit hm he
  unfold HasOrder at *
  have ht := (hc.div_const (m : ℝ)).const_mul (folded h (ratio n m))
  rw [div_self (by positivity : (m : ℝ) ≠ 0), mul_one] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [bend, chart]
  ring

def Equivalent (h k : Coeff) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ModAffine (chart h n m) (chart k n m)

def localSetoid : Setoid Coeff where
  r := Equivalent
  iseqv := ⟨fun _ _ _ _ _ => ModAffine.refl _,
    fun h _ _ hn hm => (h _ _ hn hm).symm,
    fun h k _ _ hn hm => (h _ _ hn hm).trans (k _ _ hn hm)⟩

/-- Rational crossings determine the continuous folded profile. -/
theorem equivalent_iff (h k : Coeff) : Equivalent h k ↔ folded h = folded k := by
  constructor
  · intro he
    have e : EqOn (folded h) (folded k) ratios := by
      rintro _ ⟨n, m, hn, hm, rfl⟩
      have hl := (he n m hn hm).transport (chart_order h hn hm)
      exact hl.value.symm.trans (chart_order k hn hm).value
    funext x
    exact e.closure (continuous_folded h) (continuous_folded k) (ratios_dense x)
  · intro he n m _ _
    unfold chart
    rw [he]
    exact ModAffine.refl _

theorem eval_eq {h k : Coeff} (he : Equivalent h k) : evalCoeff h = evalCoeff k := by
  have aux (f : Coeff) : K (folded f) = evalCoeff f + evalCoeff f := by
    have hd : ContDiff ℝ 1 (fun x => f.val (-x)) := f.property.1.comp contDiff_neg
    have hc : HasCompactSupport (fun x => f.val (-x)) :=
      f.property.2.comp_homeomorph (Homeomorph.neg ℝ)
    change K (f.val + fun x => f.val (-x)) = _
    rw [K_add f.property.1 f.property.2 hd hc, K_neg]
    rfl
  have eh := aux h
  rw [(equivalent_iff h k).mp he, aux k] at eh
  linarith

abbrev LocalDivisors := Quotient localSetoid

def classOf (h : Coeff) : LocalDivisors := Quotient.mk localSetoid h

def onDivisors : LocalDivisors → ℝ :=
  Quotient.lift evalCoeff (fun _ _ he => eval_eq he)

theorem onDivisors_class (h : Coeff) : onDivisors (classOf h) = K h.val := rfl

/-- Invariance under reversing the two rulings, without requiring even inputs. -/
def reverse (h : Coeff) : Coeff :=
  ⟨fun x => h.val (-x), h.property.1.comp contDiff_neg,
    h.property.2.comp_homeomorph (Homeomorph.neg ℝ)⟩

theorem class_reverse (h : Coeff) : classOf (reverse h) = classOf h := by
  apply Quotient.sound
  apply (equivalent_iff _ _).mpr
  funext x
  simp [folded, reverse, add_comm]

variable {S : Surface} (G : Graphs S)

/-- A surface equivalence must respect these restrictions to use this route. -/
def RespectsLocal : Prop := ∀ h k, coeffClass G h = coeffClass G k → Equivalent h k

theorem descends (hr : RespectsLocal G) : Descends G := by
  intro h k he
  exact eval_eq (hr h k he)

end
end WeilF1.Geometry.Germ
