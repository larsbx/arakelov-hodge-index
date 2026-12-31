import ArakelovHodge.TranslationComparison

/-!
# Sections with gluing on one ruling

Use X = exp s, Y = exp t. On X = 1 identify the fibres at the pairs
exp(±x) with multiplier given by the exponential of the orbit degree.
The basis in X is 1, X-1, (X-1)^2, ... . Only the first column is
constrained. No intersection number occurs in this definition.
-/

open Real Module
namespace WeilF1.Geometry.Plane.Ruling
noncomputable section

variable {m : ℕ} (x : Fin m → ℝ)

def width (d : ℝ) := ⌊d+1⌋₊
def first (d : ℝ) : ℕ := if 0 ≤ d then 1 else 0

abbrev Line (e : ℝ) := Fin (width e) → ℝ

def evalAt (e y : ℝ) : Line e →ₗ[ℝ] ℝ where
  toFun c := ∑ i, c i * y ^ i.val
  map_add' c d := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.mul_sum, mul_assoc]

def twist (F : Band) (u : ℝ) := exp (row F u + row F (-u))

theorem twist_restrict (F : Band) (p : Nat.Primes) (a u : ℝ) :
    twist F u = exp (Germ.Orbit.degree p (restrict p a u F)) := by
  rw [degree_restrict, twist]

theorem twist_add (F G : Band) (u : ℝ) :
    twist (F + G) u = twist F u * twist G u := by
  simp only [twist, map_add, Pi.add_apply, ← exp_add]
  congr 1
  ring

def matching (F : Band) (e : ℝ) : Line e →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun j =>
    evalAt e (exp (x j)) - twist F (x j) • evalAt e (exp (-x j))

abbrev Slice (F : Band) (e : ℝ) := ↥(LinearMap.ker (matching x F e))

/-- The second factor records the coefficients divisible by X-1. -/
abbrev H0 (D : Classes) :=
  (Fin (first D.2.1) → Slice x D.1 D.2.2) ×
    (Fin ⌊D.2.1⌋₊ × Fin (width D.2.2) → ℝ)

def h (D : Classes) : ℝ := finrank ℝ (H0 x D)

def cut (D : Classes) :
    H0 x D →ₗ[ℝ] (Fin (first D.2.1) → Slice x D.1 D.2.2) :=
  LinearMap.fst _ _ _

theorem cut_surjective (D : Classes) : Function.Surjective (cut x D) :=
  fun s => ⟨(s, 0), rfl⟩

theorem cut_kernel (D : Classes) (s : H0 x D) :
    s ∈ LinearMap.ker (cut x D) ↔ s.1 = 0 := Iff.rfl

theorem matching_eq (D : Classes) (s : H0 x D) (i : Fin (first D.2.1)) (j : Fin m) :
    evalAt D.2.2 (exp (x j)) (s.1 i).val =
      twist D.1 (x j) * evalAt D.2.2 (exp (-x j)) (s.1 i).val := by
  have he := congrFun (LinearMap.mem_ker.mp (s.1 i).property) j
  exact sub_eq_zero.mp he

def loss (D : Classes) : ℝ := finrank ℝ (LinearMap.range (matching x D.1 D.2.2))

theorem loss_le (D : Classes) : loss x D ≤ m := by
  have hl := (LinearMap.range (matching x D.1 D.2.2)).finrank_le
  rw [finrank_pi, Fintype.card_fin] at hl
  unfold loss
  exact_mod_cast hl

theorem loss_nonneg (D : Classes) : 0 ≤ loss x D := by unfold loss; positivity
theorem h_nonneg (D : Classes) : 0 ≤ h x D := by unfold h; positivity

theorem split_dim (D : Classes) :
    finrank ℝ (H0 x D) = first D.2.1 * finrank ℝ (Slice x D.1 D.2.2) +
      ⌊D.2.1⌋₊ * width D.2.2 := by
  rw [finrank_prod, finrank_pi_fintype, finrank_pi]
  simp

theorem dim (D : Classes) (hd : 0 ≤ D.2.1) :
    h x D + loss x D = (width D.2.1 : ℝ) * width D.2.2 := by
  have hr := (matching x D.1 D.2.2).finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hr
  unfold h loss
  rw [split_dim, first, ite_eq_left hd, one_mul, show width D.2.1 = ⌊D.2.1⌋₊ + 1 from
    Nat.floor_add_one hd]
  norm_cast
  rw [add_mul, one_mul]
  unfold Slice
  omega

theorem left_zero (D : Classes) (hd : D.2.1 < 0) : h x D = 0 := by
  unfold h
  rw [split_dim, first, ite_eq_right (not_le.mpr hd)]
  simp [Nat.floor_eq_zero.mpr (show D.2.1 < 1 by linarith)]

theorem right_zero (D : Classes) (he : D.2.2 < 0) : h x D = 0 := by
  rcases lt_or_ge D.2.1 0 with hd | hd
  · exact left_zero x D hd
  have hw : width D.2.2 = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hh := dim x D hd
  rw [hw, Nat.cast_zero, mul_zero] at hh
  linarith [loss_nonneg x D, h_nonneg x D]

theorem degree (D : Classes) : surface.degree D = D.2.1 + D.2.2 := by
  change surface.pair D surface.F₁ + surface.pair D surface.F₂ = _
  rw [ruling₁, ruling₂]

theorem vanish (D : Classes) (hd : surface.degree D < 0) : h x D = 0 := by
  rw [degree] at hd
  rcases lt_or_ge D.2.1 0 with h₁ | h₁
  · exact left_zero x D h₁
  exact right_zero x D (by linarith)

theorem lower (D : Classes) (hd : 0 ≤ D.2.1) (he : 0 ≤ D.2.2) :
    D.2.1 * D.2.2 ≤ h x D + m := by
  have hw (a : ℝ) : a ≤ (width a : ℝ) := by
    unfold width
    linarith [Nat.lt_floor_add_one (a+1)]
  have := mul_le_mul (hw D.2.1) (hw D.2.2) he (hd.trans (hw _))
  linarith only [this, dim x D hd, loss_le x D]

def peel (D : Classes) : Classes := (D.1, D.2.1 - 1, D.2.2)

theorem peel_degree (D : Classes) : surface.degree (peel D) = surface.degree D - 1 := by
  rw [degree, degree]
  simp only [peel]
  ring

/-- Subtracting the ruling costs at most one column. -/
theorem peel_bound (D : Classes) :
    h x D ≤ h x (peel D) + width D.2.2 := by
  rcases lt_or_ge D.2.1 0 with hd | hd
  · rw [left_zero x D hd]
    exact add_nonneg (h_nonneg _ _) (by positivity)
  have hw : width D.2.1 = ⌊D.2.1⌋₊ + 1 := Nat.floor_add_one hd
  have hh := dim x D hd
  rw [hw, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hh
  rcases lt_or_ge D.2.1 1 with hl | hl
  · rw [Nat.floor_eq_zero.mpr hl, Nat.cast_zero, zero_mul] at hh
    linarith only [hh, loss_nonneg x D, h_nonneg x (peel D)]
  have he := dim x (peel D) (sub_nonneg.mpr hl)
  have hw' : width (peel D).2.1 = ⌊D.2.1⌋₊ := by simp [peel, width]
  rw [hw'] at he
  change h x (peel D) + loss x D = (⌊D.2.1⌋₊ : ℝ) * width D.2.2 at he
  linarith only [hh, he]

theorem restrict_bound (D : Classes) (hd : 0 ≤ surface.degree D) :
    h x D ≤ h x (peel D) + (surface.degree D + 1) := by
  rcases lt_or_ge D.2.1 0 with hl | hl
  · rw [left_zero x D hl]
    linarith [h_nonneg x (peel D)]
  rcases lt_or_ge D.2.2 0 with hr | hr
  · rw [right_zero x D hr]
    linarith [h_nonneg x (peel D)]
  apply (peel_bound x D).trans
  rw [degree]
  have hw : (width D.2.2 : ℝ) ≤ D.2.2 + 1 := Nat.floor_le (by linarith)
  linarith

end
end WeilF1.Geometry.Plane.Ruling
