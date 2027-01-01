import ArakelovHodge.MomentDimension

open WeilF1 WeilF1.Geometry WeilF1.Geometry.Plane

-- A single cutoff per width works for every translate. The kernel has
-- strictly positive directions, even when the width spans many returns.
example (b : ℝ) (hb : 0 < b) :
    ∃ n, ∀ a, (∃ F ∈ high a b n, 0 < defect F) ∧
      ∀ A ∈ high a b n, ∀ B ∈ high a b n,
        interaction A B ^ 2 ≤ defect A * defect B := by
  let c := cutFor hb
  refine ⟨c.size, fun a => ⟨c.kernel_nonzero a, ?_⟩⟩
  intro A ha B hb'
  have h : Coercive (high a b c.size) := fun _ hk => c.kernel_gap a hk
  exact h.mixed ha hb'

-- At fixed moments even different representatives have the same correction.
example {b : ℝ} (c : Cut b) (a : ℝ) (F G : ↥(strip a b)) (he : c.read a F = c.read a G) :
    polyPair c.poly F.val F.val = polyPair c.poly G.val G.val :=
  polyPair_factors (n := c.size) he _ (Nat.lt_succ_self _)

-- A global section argument has to control these exact infima.
example (h : Nonempty surface.Sections) (n : ℕ) :
    (centredMatrix n).PosSemidef := sections_iff_matrices.mp h n

-- Control for the tempting shortcut of checking a single arbitrary lift.
-- Both coordinate axes have positive squares. The true reduced value at
-- moment one is negative.
namespace LiftControl
noncomputable section

def x := LinearMap.fst ℝ ℝ ℝ
def y := LinearMap.snd ℝ ℝ ℝ
def z := y + (2 : ℝ) • x

def q : QuadraticForm ℝ (ℝ × ℝ) :=
  QuadraticMap.linMulLin z z - QuadraticMap.linMulLin x x

theorem formula (u : ℝ × ℝ) : q u = (u.2 + 2*u.1)^2 - u.1^2 := by
  change (u.2 + 2*u.1) * (u.2 + 2*u.1) - u.1 * u.1 = _
  ring

def D : FibreReduction.Data (ℝ × ℝ) ℝ where
  q := q
  proj := x
  onto t := ⟨(t,0), rfl⟩
  bounded t := by
    refine ⟨-(t^2), ?_⟩
    rintro _ ⟨u, rfl, rfl⟩
    change -(u.1^2) ≤ q u
    rw [formula]
    linarith only [sq_nonneg (u.2 + 2*u.1)]

example (t : ℝ) : 0 ≤ q (t,0) ∧ 0 ≤ q (0,t) := by
  rw [formula, formula]
  dsimp
  constructor <;> nlinarith [sq_nonneg t]

example : D.reduced 1 = -1 := by
  apply le_antisymm
  · have h := D.lower (show D.proj (1,-2) = 1 from rfl)
    change D.reduced 1 ≤ q (1,-2) at h
    rw [formula] at h
    norm_num at h
    exact h
  · apply (D.glb 1).2
    rintro _ ⟨u, hu, rfl⟩
    change u.1 = 1 at hu
    change -1 ≤ q u
    rw [formula, hu]
    nlinarith [sq_nonneg (u.2 + 2)]

end
end LiftControl
