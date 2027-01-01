import ArakelovHodge.BandMoments

/-!
# Realization of arbitrary finite moment data on any open interval

Multiply a polynomial by one fixed smooth bump. The moment matrix is
invertible by integrating the square of the polynomial against the bump.
-/

open Polynomial Set MeasureTheory
namespace WeilF1.Geometry.Plane
noncomputable section

variable {z : ℝ} (w : ContDiffBump z)

def packet (p : ℝ[X]) : Coeff :=
  ⟨fun t => w t * p.eval t, w.contDiff.mul (by
    simpa using (p.contDiff_aeval (𝕜 := ℝ) 1)), w.hasCompactSupport.mul_right⟩

def packetMap : ℝ[X] →ₗ[ℝ] Band where
  toFun p := smear (packet w p)
  map_add' p q := by
    apply row_injective
    rw [map_add, row_smear, row_smear, row_smear]
    funext t
    simp [packet, mul_add]
  map_smul' r p := by
    apply row_injective
    rw [map_smul, row_smear, row_smear]
    funext t
    simp [packet, eval_smul, mul_left_comm]

theorem row_packet (p : ℝ[X]) (t : ℝ) :
    row (packetMap w p) t = w t * p.eval t := congrFun (row_smear (packet w p)) t

theorem packet_injective {n : ℕ} (p : ℝ[X]) (hd : p.degree < n)
    (hm : momentsMap n (packetMap w p) = 0) : p = 0 := by
  by_contra hne
  have he := eval_moments (hm.trans (map_zero (momentsMap n)).symm) p
    ((natDegree_lt_iff_degree_lt hne).mpr hd)
  simp only [map_zero, Pi.zero_apply, zero_mul, integral_zero] at he
  obtain ⟨t,ht,hp⟩ : ∃ t ∈ Ioo (z-w.rIn) (z+w.rIn), p.eval t ≠ 0 := by
    by_contra! h
    apply hne
    exact p.eq_zero_of_infinite_isRoot
      ((Set.Ioo_infinite (show z-w.rIn < z+w.rIn by linarith [w.rIn_pos])).mono
        (fun t ht => h t ht))
  have hw : w t = 1 := w.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2])
  have hc := (smooth (packetMap w p)).continuous.mul p.continuous
  have hpos : 0 < ∫ y, row (packetMap w p) y * p.eval y := by
    apply integral_pos_of_integrable_nonneg_ne_zero hc
      (hc.integrable_of_hasCompactSupport (compact _).mul_right) _ (x := t)
    · rw [Pi.mul_apply, row_packet, hw, one_mul]
      exact mul_ne_zero hp hp
    intro y
    rw [Pi.mul_apply, row_packet, mul_assoc]
    exact mul_nonneg w.nonneg (mul_self_nonneg _)
  exact hpos.ne he.symm

def packets (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Band :=
  (packetMap w).comp ((degreeLT ℝ n).subtype.comp (degreeLTEquiv ℝ n).symm.toLinearMap)

theorem packet_bijective (n : ℕ) :
    Function.Bijective ((momentsMap n).comp (packets w n)) := by
  suffices h : Function.Injective ((momentsMap n).comp (packets w n)) from
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  let p := (degreeLTEquiv ℝ n).symm y
  have hp : p.val = 0 := packet_injective w p.val (mem_degreeLT.mp p.property) hy
  have he : (degreeLTEquiv ℝ n).symm y = 0 := Subtype.ext hp
  exact (map_eq_zero_iff _ (degreeLTEquiv ℝ n).symm.injective).mp he

theorem moments_onto (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (y : Fin n → ℝ) :
    ∃ F ∈ strip a b, momentsMap n F = y := by
  let w : ContDiffBump (a+b/2) := ⟨b/4, b/2, by positivity, by linarith⟩
  obtain ⟨v,hv⟩ := (packet_bijective w n).2 y
  refine ⟨packets w n v, ?_, hv⟩
  intro t ht
  have hw : w t = 0 := w.zero_of_le_dist (by
    rw [Real.dist_eq]
    change b/2 ≤ _
    apply le_of_not_gt
    intro h
    exact ht (by constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]))
  change row (packetMap w ((degreeLTEquiv ℝ n).symm v).val) t = 0
  rw [row_packet, hw, zero_mul]

/-- No finite initial list of moments detects every nonzero band. -/
theorem vanishing_moments_nonzero (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ F ∈ strip a b, momentsMap n F = 0 ∧ F ≠ 0 := by
  obtain ⟨F,hf,he⟩ := moments_onto a hb (n+1) (fun i => if i.val = n then 1 else 0)
  refine ⟨F, hf, ?_, ?_⟩
  · funext i
    have h := congrFun he (Fin.castSucc i)
    change momentsMap n F i = (if i.val = n then 1 else 0) at h
    rw [ite_eq_right (ne_of_lt i.isLt)] at h
    exact h
  · intro hz
    rw [hz, map_zero] at he
    have h := congrFun he (Fin.last n)
    simp at h

end
end WeilF1.Geometry.Plane
