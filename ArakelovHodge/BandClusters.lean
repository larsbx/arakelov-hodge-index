import ArakelovHodge.StripSections

/-!
# A geometric support criterion allowing prime returns

A bounded union of separated clusters can have arbitrarily large
diameter. The cost of its finite places is bounded by the return mass
of the entire difference interval. A large enough logarithmic gap in
the difference set pays this cost and both ruling terms.
-/

open Real Set MeasureTheory
open FleetWeilCriterion (auto auto_apply)
namespace WeilF1.Geometry.Plane
noncomputable section

def window (b t : ℝ) : ℝ := if |t| ≤ b then 1 else 0
def budget (b : ℝ) := ∑' p : Nat.Primes, weilNonArchimedean p (window b)

theorem prime_bound {b : ℝ} (F : Band) (hv : ∀ t, b < |t| → auto (row F) t = 0) :
    (∑' p : Nat.Primes, weilNonArchimedean p (auto (row F))) ≤ budget b * mass F := by
  have hw : ∀ t, b < |t| → window b t = 0 :=
    fun t ht => by simp [window, not_le.mpr ht]
  have peak (t : ℝ) : auto (row F) t ≤ window b t * mass F := by
    rcases le_or_gt |t| b with ht | ht
    · rw [window, ite_eq_left ht, one_mul]
      exact
        (show auto (row F) t ≤ mass F from Energy.peak (smooth F).continuous (compact F) t)
    rw [hw _ ht, hv _ ht, zero_mul]
  unfold budget
  rw [← tsum_mul_right]
  apply (primes_summable hv).tsum_le_tsum _ ((primes_summable hw).mul_right _)
  intro p
  rw [weilNonArchimedean_eq, weilNonArchimedean_eq, mul_assoc, ← tsum_mul_right]
  apply mul_le_mul_of_nonneg_left _ (period_pos p).le
  apply (naTerm_summable p.prop.one_lt hv).tsum_le_tsum _
    ((naTerm_summable p.prop.one_lt hw).mul_right _)
  intro j
  rw [naTerm, naTerm, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (peak _) (peak _)) (exp_pos _).le

def charge (b : ℝ) := log (4 * π) + eulerMascheroniConstant +
    (∫ x in Ioi (0 : ℝ), ShortSupport.envelope x) + budget b + 4*b*exp (b/2) + 1

/-- The gap need only concern shifts up to L. All prime returns above
L remain in the comparison, with no cancellation assumed. -/
theorem cluster_gap {b r L : ℝ} (hb : 0 < b) (hr : 0 < r) (hl : r ≤ L) (h1 : L ≤ 1)
    (hc : exp 1 * charge b ≤ log L - log r) (F : Band)
    (hv : ∀ t, b < |t| → auto (row F) t = 0)
    (hg : ∀ t, |t| ∈ Ioc r L → auto (row F) t = 0) : mass F ≤ defect F := by
  have ha := ShortSupport.annulus hr hl h1 (composed F F).property.1
    (composed F F).property.2 (Energy.peak (smooth F).continuous (compact F)) (mass_nonneg F) hg
  have hm := moment_wide hb F hv
  have hp := prime_bound F hv
  have ht := mul_le_mul_of_nonneg_left hc (div_nonneg (mass_nonneg F) (exp_pos 1).le)
  rw [← mul_assoc, div_mul_cancel₀ _ (exp_pos 1).ne'] at ht
  unfold charge at ht
  unfold defect
  rw [intersection_eq]
  change mass F ≤ 2 * forward F * backward F -
    (weilArchimedean (auto (row F)) + ∑' p : Nat.Primes, weilNonArchimedean p (auto (row F)))
  unfold mass at *
  linarith only [hm, ht, ha, hp]

theorem gap_exists (b L : ℝ) (hl : 0 < L) :
    ∃ r, 0 < r ∧ r ≤ L ∧ exp 1 * charge b ≤ log L - log r := by
  let r := min L (exp (log L - exp 1 * charge b))
  have hr : 0 < r := by unfold r; positivity
  have hh := log_le_log hr (show r ≤ exp (log L - exp 1 * charge b) from min_le_right _ _)
  rw [log_exp] at hh
  exact ⟨r, hr, min_le_left _ _, by linarith⟩

def supported (S : Set ℝ) : Submodule ℝ Band where
  carrier := {F | ∀ t, t ∉ S → row F t = 0}
  zero_mem' := by simp
  add_mem' {F G} hf hg t ht := by simp [hf t ht, hg t ht]
  smul_mem' c F hf t ht := by simp [hf t ht]

theorem missing_shift {S : Set ℝ} {F : Band} (hf : F ∈ supported S)
    (t : ℝ) (hd : ∀ u ∈ S, ∀ v ∈ S, u-v ≠ t) : auto (row F) t = 0 := by
  rw [auto_apply]
  have he : (fun u => row F u * row F (u-t)) = fun _ => 0 := by
    funext u
    by_cases hu : u ∈ S
    · rw [hf _ (fun hv => hd u hu (u-t) hv (by ring)), mul_zero]
    rw [hf _ hu, zero_mul]
  rw [he, integral_zero]

def Separated (S : Set ℝ) (b r L : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ b ∧ (|u-v| ≤ r ∨ L < |u-v|)

theorem separated_index {b r L : ℝ} (hb : 0 < b) (hr : 0 < r) (hl : r ≤ L) (h1 : L ≤ 1)
    (hc : exp 1 * charge b ≤ log L - log r)
    {S : Set ℝ} (hs : Separated S b r L) (F : Band) (hf : F ∈ supported S) :
    mass F ≤ defect F := by
  apply cluster_gap hb hr hl h1 hc
  · intro t ht
    apply missing_shift hf
    rintro u hu v hv rfl
    exact (not_le.mpr ht) (hs u hu v hv).1
  · intro t ht
    apply missing_shift hf
    rintro u hu v hv rfl
    exact (hs u hu v hv).2.elim (not_le.mpr ht.1) (not_lt.mpr ht.2)

/-- One scale works simultaneously for all arrangements within the given
diameter and separation bounds and all coefficients on each arrangement. -/
theorem separated_sections (b L : ℝ) (hb : 0 < b) (hl : 0 < L) (h1 : L ≤ 1) :
    ∃ r, 0 < r ∧ r ≤ L ∧ ∀ S : Set ℝ, Separated S b r L →
      Nonempty (Ruling.subsurface (supported S)).Sections := by
  obtain ⟨r, hr, hrl, hc⟩ := gap_exists b L hl
  refine ⟨r, hr, hrl, fun S hs => ⟨Ruling.subSections (m := 0) Fin.elim0 _ ?_⟩⟩
  exact fun F hf => (mass_nonneg F).trans (separated_index hb hr hrl h1 hc hs F hf)

def neighbourhood (T : Finset ℝ) (ε : ℝ) : Set ℝ :=
  {u | ∃ t ∈ T, |u-t| ≤ ε}

/-- Every finite arrangement, including exact return spacings, admits
one common thickening. This does not give a mesh-independent radius. -/
theorem finite_neighbourhood (T : Finset ℝ) :
    ∃ ε > 0, ∀ F ∈ supported (neighbourhood T ε), mass F ≤ defect F := by
  classical
  let distances := (T ×ˢ T).image (fun p => |p.1-p.2|)
  let s := insert (1 : ℝ) (distances.filter fun d => 0 < d)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hmin : 0 < s.min' hs := by
    rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]; norm_num
    exact (Finset.mem_filter.mp h).2
  have hu : s.min' hs ≤ 1 := Finset.min'_le s 1 (Finset.mem_insert_self _ _)
  have hv : 1 ≤ s.max' hs := Finset.le_max' s 1 (Finset.mem_insert_self _ _)
  let L := s.min' hs / 3
  let b := s.max' hs + 1
  have hl : 0 < L := by unfold L; positivity
  have h₁ : L ≤ 1 := by unfold L; linarith
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨r, hr, hrl, hc⟩ := gap_exists b L hl
  refine ⟨r/2, half_pos hr, separated_index hb hr hrl h₁ hc ?_⟩
  rintro u ⟨a, ha, hu'⟩ v ⟨c, hc', hv'⟩
  rw [abs_le] at hu' hv'
  by_cases he : a = c
  · have h : |u-v| ≤ r := by rw [abs_le]; constructor <;> linarith
    exact ⟨by unfold b; linarith, Or.inl h⟩
  have hm : |a-c| ∈ s := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(a,c), Finset.mem_product.mpr ⟨ha,hc'⟩, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr he)⟩
  have hd : 3*L ≤ |a-c| := by unfold L; linarith [Finset.min'_le s _ hm]
  have ht := abs_le.mp (Finset.le_max' s _ hm)
  constructor
  · unfold b
    rw [abs_le]
    constructor <;> linarith
  · right
    apply lt_of_not_ge
    intro he'
    have ht' := abs_le.mp he'
    have hx : |a-c| ≤ 2*L := by rw [abs_le]; constructor <;> linarith
    linarith

theorem finite_sections {m : ℕ} (x : Fin m → ℝ) (T : Finset ℝ) :
    ∃ ε > 0, ∃ A : (Ruling.subsurface (supported (neighbourhood T ε))).Sections,
      ∀ D, A.h D = Ruling.h x (Ruling.embed D) := by
  obtain ⟨ε, hε, h⟩ := finite_neighbourhood T
  exact ⟨ε, hε, Ruling.subSections x _ (fun F hf => (mass_nonneg F).trans (h F hf)), fun _ => rfl⟩

end
end WeilF1.Geometry.Plane
