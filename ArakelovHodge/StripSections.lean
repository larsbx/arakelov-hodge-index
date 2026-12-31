import ArakelovHodge.RulingSections
import ArakelovHodge.BandIndex

/-!
# Riemann–Roch on short strips, including both boundary rulings

The global lower estimate is deliberately separated from the dimension
calculation. The same construction works on any band submodule.
-/

namespace WeilF1.Geometry.Plane.Ruling
noncomputable section

variable {m : ℕ} (x : Fin m → ℝ)

theorem count (D : Classes) :
    D.2.1 * D.2.2 ≤ h x D + h x (-D) + m := by
  rcases le_total 0 D.2.1 with hd | hd <;> rcases le_total 0 D.2.2 with he | he
  · linarith only [lower x D hd he, h_nonneg x (-D)]
  · exact (mul_nonpos_of_nonneg_of_nonpos hd he).trans
      (add_nonneg (add_nonneg (h_nonneg _ _) (h_nonneg _ _)) (by positivity))
  · exact (mul_nonpos_of_nonpos_of_nonneg hd he).trans
      (add_nonneg (add_nonneg (h_nonneg _ _) (h_nonneg _ _)) (by positivity))
  · have h' := lower x (-D) (neg_nonneg.mpr hd) (neg_nonneg.mpr he)
    change (-D.2.1) * (-D.2.2) ≤ _ at h'
    rw [neg_mul_neg] at h'
    linarith only [h', h_nonneg x D]

theorem square (D : Classes) :
    pairing D D = 2 * D.2.1 * D.2.2 - defect D.1 := by
  unfold pairing defect
  ring

/-- Exact accounting. The section count need not see the interior
quadratic term. The entire discrepancy is displayed here. -/
theorem balance (D : Classes) :
    2 * (h x D + h x (-D)) - (pairing D D - 2 * m) =
      defect D.1 + 2 * (h x D + h x (-D) + m - D.2.1 * D.2.2) := by
  rw [square]
  ring

theorem rr_of_gap (D : Classes) (hd : 0 ≤ defect D.1) :
    pairing D D - 2 * m ≤ 2 * (h x D + h x (-D)) := by
  linarith only [balance x D, count x D, hd]

def RR : Prop := ∀ D : Classes, pairing D D - 2 * m ≤ 2 * (h x D + h x (-D))

def sections (hr : RR x) : surface.Sections where
  h := h x
  canonical := (0 : Classes)
  chi2 := -2 * m
  cost d := d + 1
  vanish := vanish x
  restrict D hd := ⟨peel D, peel_degree D, restrict_bound x D hd⟩
  rr D := by
    change Classes at D
    change pairing D D - pairing D 0 + -2 * m ≤
      2 * (h x D + h x (0 + (-1 : ℝ) • D))
    rw [pairing_symm D 0, neg_one_smul ℝ D, zero_add]
    have hz : pairing 0 D = 0 := surface.pair_zero _
    rw [hz]
    linarith only [hr D]

theorem rr_iff : RR x ↔ ∀ F : Band, 0 ≤ defect F := by
  constructor
  · intro hr F
    exact sub_nonneg.mpr (index_iff.mp (sections x hr).weak.hodge F)
  · exact fun hi D => rr_of_gap x D (hi _)

abbrev Subclasses (V : Submodule ℝ Band) := ↥V × ℝ × ℝ

def embed {V : Submodule ℝ Band} (D : Subclasses V) : Classes := (D.1.val, D.2)

def subsurface (V : Submodule ℝ Band) : Surface where
  Cl := Subclasses V
  zero := 0
  add := (· + ·)
  smul c D := c • D
  pair D E := pairing (embed D) (embed E)
  pair_symm D E := pairing_symm (embed D) (embed E)
  pair_add D E A := pairing_add (embed D) (embed E) (embed A)
  pair_smul c D E := pairing_smul c (embed D) (embed E)
  pair_zero E := surface.pair_zero (embed E)
  F₁ := (0, 0, 1)
  F₂ := (0, 1, 0)
  F11 := surface.F11
  F22 := surface.F22
  F12 := surface.F12

set_option maxHeartbeats 800000 in
def subSections (V : Submodule ℝ Band) (hv : ∀ F ∈ V, 0 ≤ defect F) :
    (subsurface V).Sections where
  h D := h x (embed D)
  canonical := (0 : Subclasses V)
  chi2 := -2 * m
  cost d := d + 1
  vanish D hd := vanish x (embed D) hd
  restrict D hd := ⟨(D.1, D.2.1-1, D.2.2), peel_degree (embed D), restrict_bound x (embed D) hd⟩
  rr D := by
    change Subclasses V at D
    change pairing (embed D) (embed D) - pairing (embed D) 0 + -2 * m ≤
      2 * (h x (embed D) + h x (embed (0 + (-1 : ℝ) • D)))
    rw [neg_one_smul ℝ D, zero_add, pairing_symm (embed D) 0]
    have hz : pairing 0 (embed D) = 0 := surface.pair_zero _
    rw [hz]
    have hi := rr_of_gap x (embed D) (hv _ D.1.property)
    change _ ≤ 2 * (h x (embed D) + h x (-(embed D)))
    linarith only [hi]

/-- No sign or moment assumption. All real classes of this strip are allowed. -/
def stripSections (a : ℝ) {R : ℝ} (hr : Narrow R) : (subsurface (strip a R)).Sections :=
  subSections x (strip a R) fun F hf => sub_nonneg.mpr (strip_index hr F hf)

theorem strip_hodge (a : ℝ) {R : ℝ} (hr : Narrow R) (D : Subclasses (strip a R))
    (hd : surface.degree (embed D) = 0) : surface.pair (embed D) (embed D) ≤ 0 :=
  (stripSections (m := 0) Fin.elim0 a hr).index D hd

end
end WeilF1.Geometry.Plane.Ruling
