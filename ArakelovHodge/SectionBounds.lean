import Mathlib
import SpecZNeg2.WeakHodge

/-!
# A surface criterion for weak Hodge, independent of the test space

This module has no Weil input. A candidate must supply a section estimate under
restriction and a surface Riemann–Roch lower bound with duality. These are hypotheses.
-/

open SpecZNeg2

namespace WeilF1

/-- Intersection data before any index theorem or choice of independent families. -/
structure Surface extends BilinSpace ℝ where
  F₁ : Cl
  F₂ : Cl
  F11 : pair F₁ F₁ = 0
  F22 : pair F₂ F₂ = 0
  F12 : pair F₁ F₂ = 1

namespace Surface

noncomputable section

variable (S : Surface)

/-- Taking the tropical join as class addition would annihilate the pairing. -/
theorem idempotent_radical (D : S.Cl) (h : S.add D D = D) (C : S.Cl) :
    S.pair D C = 0 := by
  have he := S.pair_add D D C
  rw [h] at he
  linarith

theorem ruling_not_idempotent : S.add S.F₁ S.F₁ ≠ S.F₁ := by
  intro h
  exact one_ne_zero (S.F12.symm.trans (S.idempotent_radical _ h S.F₂))

/-- An additive real intersection with any fixed class kills a torsion input.
Apply with n = p - 1 on the degree-zero part of a periodic orbit. -/
theorem torsion_pair_zero {M : Type} [AddCommGroup M] (L : M →+ ℝ)
    (D : M) {n : ℕ} (hn : 0 < n) (hd : n • D = 0) : L D = 0 := by
  have h := congrArg L hd
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- Degree against the sum of the rulings. -/
def degree (D : S.Cl) : ℝ := S.pair D S.F₁ + S.pair D S.F₂

/-- Restrict along a divisor of degree one. Only the resulting descent in degree
and a uniform cost per slice are used. The dual term in RR uses the same section
function. Here chi2 denotes twice the constant term. -/
structure Sections where
  h : S.Cl → ℝ
  canonical : S.Cl
  chi2 : ℝ
  cost : ℝ → ℝ
  vanish : ∀ D, S.degree D < 0 → h D = 0
  restrict : ∀ D, 0 ≤ S.degree D → ∃ E, S.degree E = S.degree D - 1 ∧
    h D ≤ h E + cost (S.degree D)
  rr : ∀ D, S.pair D D - S.pair D canonical + chi2 ≤
    2 * (h D + h (S.add canonical (S.smul (-1) D)))

variable {S} (A : S.Sections)

/-- A degree slice has a uniform bound, even if infinitely many classes occur. -/
theorem Sections.bounded (d : ℝ) :
    ∃ C : ℝ, ∀ D, S.degree D = d → A.h D ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact ⟨0, fun D hD => (A.vanish D (hD.trans_lt hn)).le⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨C, hC⟩ := ih (d - 1) (by linarith)
    refine ⟨max 0 (C + A.cost d), ?_⟩
    intro D hD
    rcases lt_or_ge (S.degree D) 0 with h | h
    · rw [A.vanish D h]
      exact le_max_left _ _
    obtain ⟨E, he, hb⟩ := A.restrict D h
    rw [hD] at he hb
    apply le_trans hb
    apply le_trans _ (le_max_right (0 : ℝ) (C + A.cost d))
    linarith only [hC E he]

include A in
/-- Apply RR to both signs of a multiple. The canonical linear terms cancel. -/
theorem Sections.index (D : S.Cl) (hd : S.degree D = 0) : S.pair D D ≤ 0 := by
  obtain ⟨a, ha⟩ := A.bounded 0
  obtain ⟨b, hb⟩ := A.bounded (S.degree A.canonical)
  have bound (t : ℝ) :
      t * t * S.pair D D - t * S.pair D A.canonical + A.chi2 ≤ 2 * (a + b) := by
    have ht : S.degree (S.smul t D) = 0 := by
      unfold degree at hd ⊢
      rw [S.pair_smul, S.pair_smul, ← mul_add, hd, mul_zero]
    have hu : S.degree (S.add A.canonical (S.smul (-1) (S.smul t D))) =
        S.degree A.canonical := by
      unfold degree at ht ⊢
      rw [S.pair_add, S.pair_add, S.pair_smul (-1), S.pair_smul (-1)]
      linarith
    have hr := A.rr (S.smul t D)
    rw [S.pair_smul, S.pair_smul_right, S.pair_smul] at hr
    linarith only [hr, ha _ ht, hb _ hu]
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((2 * (a + b) - A.chi2) / S.pair D D))
  have hn1 := (max_lt_iff.mp hn).1
  have hn2 := (div_lt_iff₀ hpos).mp (max_lt_iff.mp hn).2
  have hmul := mul_le_mul_of_nonneg_right
    (show (n : ℝ) ≤ (n : ℝ) * n by nlinarith) hpos.le
  linarith only [bound n, bound (-(n : ℝ)), hn2, hmul]

/-- Core numerical independence and strict Hodge now follow via WeakF1. -/
def Sections.weak (A : S.Sections) : WeakF1 ℝ where
  toBilinSpace := S.toBilinSpace
  F₁ := S.F₁
  F₂ := S.F₂
  F11 := S.F11
  F22 := S.F22
  F12 := S.F12
  hodge D h₁ h₂ := A.index D (by rw [degree, h₁, h₂, add_zero])

end

end Surface
end WeilF1
