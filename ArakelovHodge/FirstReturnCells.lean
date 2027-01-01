import ArakelovHodge.LogarithmicMinorant

/-!
# Exact integration on the rational cells

The coefficients are in the centred variable. Endpoints are supplied
in physical time. Changing the function on the cuts costs nothing.
-/

open MeasureTheory Set
namespace WeilF1.LogarithmicMoments

def cellQ (a b : ℚ) (c : List ℚ) : ℚ :=
  (7/20) * ∑ j ∈ Finset.range c.length, c[j]! *
    (((20/7*b-1)^(j+1) - (20/7*a-1)^(j+1))/(j+1))

noncomputable def centred (c : List ℚ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range c.length, (c[j]! : ℝ) * z^j

theorem cell_integral {a b : ℚ} (hab : a ≤ b) (c : List ℚ) {f : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (a : ℝ) (b : ℝ), f t = centred c (coord t)) :
    (∫ t in (a:ℝ)..(b:ℝ), f t) = (cellQ a b c : ℝ) := by
  have he : (∫ t in (a:ℝ)..(b:ℝ), f t) =
      ∫ t in (a:ℝ)..(b:ℝ), centred c (20/7*t-1) := by
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hab',
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [h t ht, show coord t = 20/7*t-1 by unfold coord width; ring]
  rw [he, intervalIntegral.integral_comp_mul_sub (centred c) (by norm_num : (20/7:ℝ) ≠ 0),
    smul_eq_mul]
  unfold centred
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_pow]
    unfold cellQ
    rw [show (20/7:ℝ)⁻¹ = 7/20 by norm_num]
    push_cast
    <;> rfl
  · exact fun j _ => (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

def cellsQ (l m r : List ℚ) : ℚ :=
  cellQ 0 (7/1000) l + cellQ (7/1000) (693/1000) m + cellQ (693/1000) (7/10) r

theorem cells_integral {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 width))
    (l m r : List ℚ)
    (hl : ∀ t ∈ Ioo 0 (7/1000), f t = centred l (coord t))
    (hm : ∀ t ∈ Ioo (7/1000) (693/1000), f t = centred m (coord t))
    (hr : ∀ t ∈ Ioo (693/1000) width, f t = centred r (coord t)) :
    (∫ t in Icc 0 width, f t) = (cellsQ l m r : ℝ) := by
  have hleft := cell_integral (a := 0) (b := 7/1000) (by norm_num) l (f := f)
    (by push_cast; exact hl)
  have hmid := cell_integral (a := 7/1000) (b := 693/1000) (by norm_num) m (f := f)
    (by push_cast; exact hm)
  have hright := cell_integral (a := 693/1000) (b := 7/10) (by norm_num) r (f := f)
    (by push_cast; exact hr)
  have sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ width) :
      IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hi.mono_set fun _ ht => ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  have hw : (693/1000 : ℝ) ≤ width := by norm_num [width]
  push_cast at hleft hmid hright
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by norm_num) hw)
      (sub (by norm_num) hw le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (sub le_rfl (by norm_num) (by norm_num [width] : (7/1000 : ℝ) ≤ width))
      (sub (by norm_num) (by norm_num) hw), hleft, hmid, width, hright, cellsQ,
    Rat.cast_add, Rat.cast_add]

end WeilF1.LogarithmicMoments
