module

public import Mathlib

@[expose] public section

/-!
# Infima of a quadratic form along linear fibres

The source can be infinite dimensional and the form can be indefinite.
Only a lower bound on each individual fibre is needed. No minimizer or
topology on either vector space is required.
-/

open Filter Topology QuadraticMap
namespace WeilF1.FibreReduction
noncomputable section

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

structure Data (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] where
  q : QuadraticForm ℝ V
  proj : V →ₗ[ℝ] W
  onto : Function.Surjective proj
  bounded : ∀ y, BddBelow {r | ∃ v, proj v = y ∧ q v = r}

namespace Data
variable (D : Data V W)

def value (y : W) := sInf {r | ∃ v, D.proj v = y ∧ D.q v = r}

theorem glb (y : W) : IsGLB {r | ∃ v, D.proj v = y ∧ D.q v = r} (D.value y) := by
  obtain ⟨v,hv⟩ := D.onto y
  exact isGLB_csInf ⟨D.q v, v, hv, rfl⟩ (D.bounded y)

theorem lower {v : V} {y : W} (hv : D.proj v = y) : D.value y ≤ D.q v :=
  (D.glb y).1 ⟨v, hv, rfl⟩

def Minimizes (y : W) (u : ℕ → V) : Prop :=
  (∀ n, D.proj (u n) = y) ∧ Tendsto (fun n => D.q (u n)) atTop (𝓝 (D.value y))

theorem minimizing (y : W) : ∃ u, D.Minimizes y u := by
  obtain ⟨v,hv⟩ := D.onto y
  obtain ⟨f, _, ht, hf⟩ := exists_seq_tendsto_sInf
    (S := {r | ∃ u, D.proj u = y ∧ D.q u = r}) ⟨D.q v, v, hv, rfl⟩ (D.bounded y)
  change ∀ n, ∃ u, D.proj u = y ∧ D.q u = f n at hf
  choose u hu he using hf
  exact ⟨u, hu, by simp_rw [he]; exact ht⟩

theorem smul_le (c : ℝ) (x : W) : D.value (c • x) ≤ c*c * D.value x := by
  obtain ⟨u, hu, ht⟩ := D.minimizing x
  apply ge_of_tendsto (ht.const_mul (c*c))
  filter_upwards with n
  have h := D.lower (show D.proj (c • u n) = c • x by rw [map_smul, hu])
  simpa only [QuadraticMap.map_smul, smul_eq_mul] using h

theorem smul (c : ℝ) (x : W) : D.value (c • x) = c*c * D.value x := by
  apply le_antisymm (D.smul_le c x)
  by_cases hc : c = 0
  · subst c
    have h := D.smul_le 2 (0 : W)
    rw [smul_zero] at h
    rw [zero_smul, zero_mul, zero_mul]
    linarith
  have h := D.smul_le c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc] at h
  apply (mul_le_mul_of_nonneg_left h (mul_self_nonneg c)).trans
  exact le_of_eq (by field_simp)

theorem parallelogram (u v : V) :
    D.q (u+v) + D.q (u-v) = 2 * D.q u + 2 * D.q v := by
  have h := D.q.polar_neg_right u v
  rw [polar, polar, QuadraticMap.map_neg, ← sub_eq_add_neg] at h
  linarith

theorem para_le (x y : W) :
    D.value (x+y) + D.value (x-y) ≤ 2 * D.value x + 2 * D.value y := by
  obtain ⟨u, hu, ht⟩ := D.minimizing x
  obtain ⟨v, hv, hs⟩ := D.minimizing y
  apply ge_of_tendsto ((ht.const_mul 2).add (hs.const_mul 2))
  filter_upwards with n
  rw [← D.parallelogram]
  exact add_le_add (D.lower (by rw [map_add, hu, hv])) (D.lower (by rw [map_sub, hu, hv]))

theorem para (x y : W) :
    D.value (x+y) + D.value (x-y) = 2 * D.value x + 2 * D.value y := by
  have h := D.para_le (x+y) (x-y)
  rw [show x+y+(x-y) = (2 : ℝ) • x by rw [two_smul]; abel,
    show x+y-(x-y) = (2 : ℝ) • y by rw [two_smul]; abel, D.smul, D.smul] at h
  linarith only [h, D.para_le x y]

variable {D} {x y : W} {u v : ℕ → V}

theorem Minimizes.add (hu : D.Minimizes x u) (hv : D.Minimizes y v) :
    D.Minimizes (x+y) (fun n => u n + v n) := by
  have he (n : ℕ) : D.proj (u n + v n) = x+y := by rw [map_add, hu.1, hv.1]
  refine ⟨he, ?_⟩
  have h := ((hu.2.const_mul 2).add (hv.2.const_mul 2)).sub_const (D.value (x-y))
  rw [← D.para, add_sub_cancel_right] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun n => D.lower (he n)
  intro n
  have hl := D.lower (show D.proj (u n - v n) = x-y by rw [map_sub, hu.1, hv.1])
  dsimp
  linarith only [hl, D.parallelogram (u n) (v n)]

theorem Minimizes.scale (hu : D.Minimizes x u) (c : ℝ) :
    D.Minimizes (c • x) (fun n => c • u n) := by
  refine ⟨fun n => by rw [map_smul, hu.1], ?_⟩
  simp only [D.smul, QuadraticMap.map_smul, smul_eq_mul]
  exact hu.2.const_mul _

theorem Minimizes.cross (hu : D.Minimizes x u) (hv : D.Minimizes y v) :
    Tendsto (fun n => polar D.q (u n) (v n)) atTop (𝓝 (polar D.value x y)) :=
  (((hu.add hv).2).sub hu.2).sub hv.2

variable (D)

def reduced : QuadraticForm ℝ W :=
  QuadraticMap.ofPolar D.value (fun c x => D.smul c x)
    (by
      intro a b c
      obtain ⟨f, hf⟩ := D.minimizing a
      obtain ⟨g, hg⟩ := D.minimizing b
      obtain ⟨k, hk⟩ := D.minimizing c
      have h := (hf.add hg).cross hk
      simp only [QuadraticMap.polar_add_left] at h
      exact tendsto_nhds_unique h ((hf.cross hk).add (hg.cross hk)))
    (by
      intro c a b
      obtain ⟨f, hf⟩ := D.minimizing a
      obtain ⟨g, hg⟩ := D.minimizing b
      have h := (hf.scale c).cross hg
      simp only [QuadraticMap.polar_smul_left, smul_eq_mul] at h
      exact tendsto_nhds_unique h ((hf.cross hg).const_mul c))

theorem nonneg_iff : (∀ v, 0 ≤ D.q v) ↔ ∀ y, 0 ≤ D.reduced y := by
  constructor
  · intro h y
    apply (D.glb y).2
    rintro _ ⟨v, _, rfl⟩
    exact h v
  · exact fun h v => (h (D.proj v)).trans (D.lower rfl)

end Data
end
end WeilF1.FibreReduction
