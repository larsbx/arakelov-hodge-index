import ArakelovHodge.StripSections

/-!
# Extending the short-strip index calculation

Peel off a strip of fixed width R with a smooth transition across
half its width. A failed global index estimate would already give a
failed two-by-two minor with one narrow strip and a nonnegative tail.
-/

open Real Set
namespace WeilF1.Geometry.Plane
noncomputable section

def interaction (A B : Band) :=
  forward A * backward B + backward A * forward B - intersection A B

theorem quadratic (A B : Band) (t : ℝ) :
    defect (t • A + B) = defect A * (t*t) + 2 * interaction A B * t + defect B := by
  simp only [defect, interaction, map_add, map_smul, smul_eq_mul]
  rw [intersection_add, intersection_smul, intersection_symm A (t • A + B),
    intersection_add, intersection_smul, intersection_symm B A,
    intersection_symm B (t • A + B), intersection_add, intersection_smul]
  ring

theorem glue (A B : Band) (ha : 0 ≤ defect A) (hb : 0 ≤ defect B)
    (hc : interaction A B ^ 2 ≤ defect A * defect B) : 0 ≤ defect (A+B) := by
  have h := quadratic A B 1
  rw [one_smul] at h
  rw [h]
  by_contra! hn
  nlinarith only [hc, sq_nonneg (defect A - defect B),
    mul_pos_of_neg_of_neg hn (show 2 * interaction A B - (defect A + defect B) < 0 by
      linarith only [ha, hb, hn])]

theorem minor_of_global (hi : ∀ F, 0 ≤ defect F) (A B : Band) :
    interaction A B ^ 2 ≤ defect A * defect B := by
  have h := discrim_le_zero (a := defect A) (b := 2 * interaction A B) (c := defect B)
    (fun t => (quadratic A B t) ▸ hi (t • A + B))
  unfold discrim at h
  linarith only [h]

/-- One shoulder and a shorter tail. No moment constraints are needed
on either summand. -/
theorem split_strip (a R L : ℝ) (hr : 0 < R) (F : Band) (hf : F ∈ strip a (R/2+L)) :
    ∃ A B : Band, F = A + B ∧ A ∈ strip a R ∧ B ∈ strip (a+R/2) L := by
  let w := fun t : ℝ => smoothTransition ((t - (a+R/2)) / (R/2))
  have hw : ContDiff ℝ 1 w :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let c : Coeff := ⟨fun t => w t * row F t, hw.mul (smooth F), (compact F).mul_left⟩
  let B := smear c
  have he (t : ℝ) : row B t = w t * row F t := congrFun (row_smear c) t
  refine ⟨F-B, B, (sub_add_cancel _ _).symm, ?_, ?_⟩
  · intro t ht
    rw [map_sub, Pi.sub_apply, he]
    by_cases hl : a ≤ t
    · have hu : a+R < t := lt_of_not_ge (fun hu => ht ⟨hl, hu⟩)
      have hw' : w t = 1 := smoothTransition.one_of_one_le
        ((le_div_iff₀ (by positivity : 0 < R/2)).mpr (by linarith))
      rw [hw', one_mul, sub_self]
    rw [hf t (fun h => hl h.1), mul_zero, sub_zero]
  · intro t ht
    rw [he]
    by_cases hl : a+R/2 ≤ t
    · have hu : a+R/2+L < t := lt_of_not_ge (fun hu => ht ⟨hl, hu⟩)
      rw [hf t (fun h => by linarith [h.2]), mul_zero]
    have hw' : w t = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [hw', zero_mul]

/-- The only unproved case is a mixed bound. The tail is already
known to have nonnegative defect at the induction step. -/
def ExtensionBound (R : ℝ) : Prop :=
  ∀ (a : ℝ) (A B : Band), A ∈ strip a R → (∀ t < a+R/2, row B t = 0) →
    0 ≤ defect B → interaction A B ^ 2 ≤ defect A * defect B

theorem global_of_extension {R : ℝ} (hr : Narrow R) (hx : ExtensionBound R) :
    ∀ F, 0 ≤ defect F := by
  have hs (n : ℕ) (a : ℝ) (F : Band) (hf : F ∈ strip a (n * (R/2))) : 0 ≤ defect F := by
    induction n generalizing a F with
    | zero =>
      apply sub_nonneg.mpr (strip_index (a := a) hr F _)
      intro t ht
      exact hf t (fun h => ht ⟨h.1, by linarith [h.2, hr.pos]⟩)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm] at hf
      obtain ⟨A, B, rfl, ha, hb⟩ := split_strip _ _ _ hr.pos F hf
      have hn := ih _ _ hb
      exact glue A B (sub_nonneg.mpr (strip_index hr A ha)) hn
        (hx a A B ha (fun t ht => hb t (fun h => (not_le.mpr ht) h.1)) hn)
  intro F
  obtain ⟨b, hb⟩ := exists_bound (compact F)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*b)/(R/2))
  rw [div_lt_iff₀ (half_pos hr.pos)] at hn
  apply hs n (-b) F
  intro t ht
  apply hb
  exact lt_of_not_ge fun h => ht ⟨(abs_le.mp h).1, by linarith [(abs_le.mp h).2]⟩

theorem extension_iff {R : ℝ} (hr : Narrow R) :
    ExtensionBound R ↔ ∀ F, 0 ≤ defect F :=
  ⟨global_of_extension hr, fun hi _ A B _ _ _ => minor_of_global hi A B⟩

theorem sections_iff_extension {R : ℝ} (hr : Narrow R) :
    Nonempty surface.Sections ↔ ExtensionBound R := by
  rw [extension_iff hr]
  constructor
  · rintro ⟨S⟩ F
    exact sub_nonneg.mpr (index_iff.mp S.weak.hodge F)
  · exact fun h => ⟨Ruling.sections (m := 0) Fin.elim0 ((Ruling.rr_iff _).mpr h)⟩

end
end WeilF1.Geometry.Plane
