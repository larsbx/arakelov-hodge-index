import ArakelovHodge.FirstReturnSchur
import ArakelovHodge.FirstReturnDefect

/-!
# Joint residuals of the logarithmic comparison

The residual has jumps at the two rational edges. The integral argument
requires square integrability, with no continuity assumption on that row.
-/

open MeasureTheory Set Matrix
namespace WeilF1.LogarithmicMoments
noncomputable section

def pairing (f g : ℝ → ℝ) := ∫ t in Icc 0 width, f t * g t

theorem joint_cs {u r : ℝ → ℝ}
    (hu : IntegrableOn (fun t => u t ^ 2) (Icc 0 width))
    (hr : IntegrableOn (fun t => r t ^ 2) (Icc 0 width))
    (hur : IntegrableOn (fun t => u t * r t) (Icc 0 width)) :
    pairing u r ^ 2 ≤ mass u * mass r := by
  have h (s : ℝ) : 0 ≤ mass u * (s*s) + 2 * pairing u r * s + mass r := by
    have hi : 0 ≤ ∫ t in Icc 0 width,
        (s*s) * u t ^ 2 + (2*s) * (u t * r t) + r t ^ 2 := by
      apply setIntegral_nonneg measurableSet_Icc
      intro t _
      nlinarith only [sq_nonneg (s*u t + r t)]
    erw [integral_add ((hu.const_mul _).add (hur.const_mul _)) hr,
      integral_add (hu.const_mul _) (hur.const_mul _),
      integral_const_mul, integral_const_mul] at hi
    unfold mass pairing
    linarith only [hi]
  have ht := discrim_le_zero h
  unfold discrim at ht
  linarith only [ht]

variable {ι : Type} [Fintype ι]

def mix (x : ι → ℝ) (p : ι → ℝ → ℝ) (t : ℝ) := ∑ i, x i * p i t

def entries (p q : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => pairing (p i) (q j)

def adjusted (p q r : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  entries p q - (10:ℝ) • entries r r

theorem pairing_mix (x : ι → ℝ) (p q : ι → ℝ → ℝ)
    (hi : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width)) :
    pairing (mix x p) (mix x q) = x ⬝ᵥ (entries p q *ᵥ x) := by
  have he (t : ℝ) : mix x p t * mix x q t =
      ∑ i, ∑ j, x i * ((p i t * q j t) * x j) := by
    unfold mix
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hij (i j : ι) :
      IntegrableOn (fun t => x i * ((p i t * q j t) * x j)) (Icc 0 width) :=
    ((hi i j).mul_const _).const_mul _
  have hi' (i : ι) :
      IntegrableOn (fun t => ∑ j, x i * ((p i t * q j t) * x j)) (Icc 0 width) :=
    integrable_finsetSum _ fun j _ => hij i j
  unfold pairing
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hij i j)]
  simp only [entries, Matrix.mulVec, Matrix.of_apply, dotProduct, pairing,
    integral_const_mul, integral_mul_const, Finset.mul_sum]

/-- The allowance keeps all correlations, including their signs. -/
theorem adjusted_value (x : ι → ℝ) (p q r : ι → ℝ → ℝ)
    (hpq : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width))
    (hrr : ∀ i j, IntegrableOn (fun t => r i t * r j t) (Icc 0 width)) :
    pairing (mix x p) (mix x q) - 10 * mass (mix x r) =
      x ⬝ᵥ (adjusted p q r *ᵥ x) := by
  have he : mass (mix x r) = pairing (mix x r) (mix x r) := by
    simp only [mass, pairing, pow_two]
  rw [he, pairing_mix x p q hpq, pairing_mix x r r hrr, adjusted, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

abbrev Modes := Fin 17 ⊕ Fin 16

theorem parity_value {S : Matrix Modes Modes ℝ}
    (h₁ : ∀ (i : Fin 17) (j : Fin 16), S (.inl i) (.inr j) = 0)
    (h₂ : ∀ (i : Fin 16) (j : Fin 17), S (.inr i) (.inl j) = 0)
    (x : Modes → ℝ) :
    x ⬝ᵥ (S *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (S.submatrix (Sum.inl : Fin 17 → Modes) Sum.inl *ᵥ (x ∘ Sum.inl)) +
      (x ∘ Sum.inr) ⬝ᵥ (S.submatrix (Sum.inr : Fin 16 → Modes) Sum.inr *ᵥ (x ∘ Sum.inr)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.submatrix_apply,
    Function.comp_apply, h₁, h₂, zero_mul, Finset.sum_const_zero, zero_add, add_zero]

/-- Reflection preserves the physical measure on the strip. -/
private theorem reflect_pairing (p q : ℝ → ℝ) :
    pairing p q = ∫ t in Icc 0 width, p (width-t) * q (width-t) := by
  unfold pairing
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le width_pos.le,
    ← intervalIntegral.integral_of_le width_pos.le,
    intervalIntegral.integral_comp_sub_left (fun s => p s * q s), sub_self, sub_zero]

def Parity (p : Modes → ℝ → ℝ) : Prop :=
  (∀ i t, p (.inl i) (width-t) = p (.inl i) t) ∧
  (∀ i t, p (.inr i) (width-t) = -p (.inr i) t)

theorem mixed_zero {p q : Modes → ℝ → ℝ} (hp : Parity p) (hq : Parity q)
    (i : Fin 17) (j : Fin 16) : entries p q (.inl i) (.inr j) = 0 := by
  have h := reflect_pairing (p (.inl i)) (q (.inr j))
  simp only [hp.1, hq.2, mul_neg, integral_neg, pairing] at h
  change pairing (p (.inl i)) (q (.inr j)) = 0
  unfold pairing
  linarith

/-- The low block uses the full response q and the residual r after
polynomial projection. Symmetry of the low entries and the column
parities suffice to eliminate the entire mixed block. -/
theorem projected_form {p q r : Modes → ℝ → ℝ}
    (hp : Parity p) (hq : Parity q) (hr : Parity r)
    (hs : (entries p q).IsSymm)
    (hpq : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width))
    (hrr : ∀ i j, IntegrableOn (fun t => r i t * r j t) (Icc 0 width))
    (x : Modes → ℝ) :
    pairing (mix x p) (mix x q) - 10 * mass (mix x r) =
      (x ∘ Sum.inl) ⬝ᵥ ((adjusted p q r).submatrix (Sum.inl : Fin 17 → Modes) Sum.inl *ᵥ (x ∘ Sum.inl)) +
      (x ∘ Sum.inr) ⬝ᵥ ((adjusted p q r).submatrix (Sum.inr : Fin 16 → Modes) Sum.inr *ᵥ (x ∘ Sum.inr)) := by
  have hzero (i : Fin 17) (j : Fin 16) : adjusted p q r (.inl i) (.inr j) = 0 := by
    simp only [adjusted, Matrix.sub_apply, Matrix.smul_apply, mixed_zero hp hq,
      mixed_zero hr hr, smul_zero, sub_zero]
  have hsym : (entries r r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [entries, Matrix.of_apply, pairing, mul_comm]
  rw [adjusted_value x p q r hpq hrr]
  apply parity_value hzero
  intro i j
  have ht : (adjusted p q r).IsSymm := hs.sub (hsym.smul (10:ℝ))
  exact (ht.apply (.inl j) (.inr i)).trans (hzero j i)

open FirstReturnArithmetic

/-- Use a residual measured in physical coordinates. The high row
can be a difference with a polynomial and need not be a compact band. -/
theorem schur_transfer {f u r : ℝ → ℝ} {L low : ℝ}
    (hu : Continuous u)
    (hL : ∀ t ∈ Icc 0 width, ∀ s ∈ Icc 0 width, |u t-u s| ≤ L*|t-s|)
    (hm : ∀ k < 33, (∫ t in Icc 0 width, u t * t ^ k) = 0)
    (hr : IntegrableOn (fun t => r t ^ 2) (Icc 0 width))
    (hur : IntegrableOn (fun t => u t * r t) (Icc 0 width))
    (hexpand : comparison f = low + 2 * pairing u r + comparison u)
    {E : Matrix (Fin 17) (Fin 17) ℝ} {O : Matrix (Fin 16) (Fin 16) ℝ}
    (hE : E.IsSymm) (hO : O.IsSymm)
    (he : GramBox.Encloses Even.center Even.radii E)
    (ho : GramBox.Encloses Odd.center Odd.radii O)
    (x : Fin 17 → ℝ) (y : Fin 16 → ℝ)
    (hform : low - 10 * mass r = x ⬝ᵥ (E *ᵥ x) + y ⬝ᵥ (O *ᵥ y)) :
    0 ≤ comparison f := by
  rw [hexpand]
  exact comparison_nonneg (by norm_num : (0:ℝ) < 1/10) (mass_nonneg u)
    (mass_nonneg r) (high_gap hu hL hm)
    (joint_cs (hu.pow 2).integrableOn_Icc hr hur)
    (Matrix.isHermitian_iff_isSymm.mpr hE) (Matrix.isHermitian_iff_isSymm.mpr hO)
    he ho x y (by rw [star_trivial, star_trivial, ← hform]; ring)

/-- A sufficient test for the actual defect on a given strip row. -/
theorem projected_defect {F : Geometry.Plane.Band} (hf : F ∈ Geometry.Plane.strip 0 width)
    {p q r : Modes → ℝ → ℝ}
    (hp : Parity p) (hq : Parity q) (hr : Parity r)
    (hs : (entries p q).IsSymm)
    (hpq : ∀ i j, IntegrableOn (fun t => p i t * q j t) (Icc 0 width))
    (hrr : ∀ i j, IntegrableOn (fun t => r i t * r j t) (Icc 0 width))
    (he : GramBox.Encloses Even.center Even.radii
      ((adjusted p q r).submatrix (Sum.inl : Fin 17 → Modes) Sum.inl))
    (ho : GramBox.Encloses Odd.center Odd.radii
      ((adjusted p q r).submatrix (Sum.inr : Fin 16 → Modes) Sum.inr))
    (x : Modes → ℝ) {u : ℝ → ℝ} {L : ℝ}
    (hu : Continuous u)
    (hL : ∀ t ∈ Icc 0 width, ∀ s ∈ Icc 0 width, |u t-u s| ≤ L*|t-s|)
    (hm : ∀ k < 33, (∫ t in Icc 0 width, u t * t ^ k) = 0)
    (hi : IntegrableOn (fun t => mix x r t ^ 2) (Icc 0 width))
    (hur : IntegrableOn (fun t => u t * mix x r t) (Icc 0 width))
    (hexpand : comparison (Geometry.Plane.row F) =
      pairing (mix x p) (mix x q) + 2 * pairing u (mix x r) + comparison u) :
    0 ≤ Geometry.Plane.defect F := by
  have hsym : (entries r r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [entries, Matrix.of_apply, pairing, mul_comm]
  have ht : (adjusted p q r).IsSymm := hs.sub (hsym.smul (10:ℝ))
  exact (schur_transfer hu hL hm hi hur hexpand (ht.submatrix _) (ht.submatrix _)
    he ho _ _ (projected_form hp hq hr hs hpq hrr x)).trans
      (Geometry.Plane.comparison_le_defect hf)

end
end WeilF1.LogarithmicMoments
