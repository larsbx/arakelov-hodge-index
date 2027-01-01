import ArakelovHodge.FullStripResponse

/-!
# A joint certificate using a full moment basis

The normalized packet lifts span every ordinary moment, including all
coordinates of the cutoff. The full response supplies the analytic
representation required by the joint residual inequality.
-/

open Matrix Polynomial MeasureTheory Set Real
namespace WeilF1.Geometry.Plane
noncomputable section

private def stripBump (a : ℝ) {b : ℝ} (hb : 0 < b) : ContDiffBump (a+b/2) :=
  ⟨b/4, b/2, by positivity, by linarith⟩

private theorem packets_mem (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (x : Fin n → ℝ) :
    packets (stripBump a hb) n x ∈ strip a b := by
  let w := stripBump a hb
  intro t ht
  have hw : w t = 0 := w.zero_of_le_dist (by
    rw [Real.dist_eq]
    change b/2 ≤ |t - (a+b/2)|
    apply le_of_not_gt
    intro h
    exact ht (by constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]))
  change row (packetMap w ((degreeLTEquiv ℝ n).symm x).val) t = 0
  rw [row_packet, hw, zero_mul]

/-- Invert the weighted moment map of the fixed strip bump. -/
def normalizedPackets (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] Band :=
  let w := stripBump a hb
  let e := LinearEquiv.ofBijective ((momentsMap n).comp (packets w n)) (packet_bijective w n)
  (packets w n).comp e.symm.toLinearMap

theorem normalizedPackets_mem (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (x : Fin n → ℝ) :
    normalizedPackets a hb n x ∈ strip a b :=
  packets_mem a hb n _

theorem normalizedPackets_moments (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ)
    (x : Fin n → ℝ) : momentsMap n (normalizedPackets a hb n x) = x := by
  let w := stripBump a hb
  let e := LinearEquiv.ofBijective ((momentsMap n).comp (packets w n)) (packet_bijective w n)
  exact e.apply_symm_apply x

def momentLifts (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (i : Fin n) : Band :=
  normalizedPackets a hb n (Pi.single i 1)

theorem combination_momentLifts (a : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (x : Fin n → ℝ) :
    combination (momentLifts a hb n) x = normalizedPackets a hb n x := by
  unfold combination momentLifts
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]

/-- Change the location of a band without changing its width. -/
def translateRow (d : ℝ) (F : Band) : Band :=
  smear ⟨fun t => row F (t-d), (smooth F).comp
    (contDiff_id.sub contDiff_const), (compact F).comp_homeomorph (Homeomorph.subRight d)⟩

theorem row_translateRow (d : ℝ) (F : Band) (t : ℝ) :
    row (translateRow d F) t = row F (t-d) := congrFun (row_smear _) t

theorem translateRow_mem {a b : ℝ} (d : ℝ) {F : Band} (hf : F ∈ strip a b) :
    translateRow d F ∈ strip (a+d) b := by
  intro t ht
  rw [row_translateRow]
  apply hf
  intro hh
  exact ht ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem convolution_translateRow (d : ℝ) (F G : Band) :
    convolution (translateRow d F) (translateRow d G) = convolution F G := by
  funext x
  simp only [convolution_row, row_translateRow]
  have he (t : ℝ) : t - x - d = (t - d) - x := by ring
  simp only [he]
  exact integral_sub_right_eq_self (fun t => row F t * row G (t-x)) d

private theorem translate_exp_moment (d k : ℝ) (F : Band) :
    (∫ t, row (translateRow d F) t * exp (k*t)) =
      exp (k*d) * ∫ t, row F t * exp (k*t) := by
  simp_rw [row_translateRow, show ∀ t, row F (t-d) * exp (k*t) =
      exp (k*d) * (row F (t-d) * exp (k*(t-d))) from fun t => by
    rw [← mul_assoc, mul_comm (exp (k*d)), mul_assoc, ← exp_add]
    congr 2
    ring]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => row F t * exp (k*t)) d]

theorem translateRow_defect (d : ℝ) (F : Band) : defect (translateRow d F) = defect F := by
  have fw (G : Band) : forward G = ∫ t, row G t * exp ((1/2)*t) := by
    change (∫ t, row G t * (exp (-t/2) * exp t)) = _
    simp_rw [← exp_add, show ∀ t : ℝ, -t/2+t = (1/2)*t from fun _ => by ring]
  have bw (G : Band) : backward G = ∫ t, row G t * exp ((-1/2)*t) := by
    change (∫ t, row G t * exp (-t/2)) = _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change row G t * exp (-t/2) = row G t * exp ((-1/2)*t)
      rw [show -t/2 = (-1/2)*t by ring]
  have hexp : exp ((1/2)*d) * exp ((-1/2)*d) = 1 := by
    rw [← exp_add, show (1/2 : ℝ)*d + (-1/2)*d = 0 by ring, exp_zero]
  rw [defect, defect, intersection_eq, intersection_eq, convolution_translateRow,
    fw (translateRow d F), bw (translateRow d F),
    translate_exp_moment, translate_exp_moment, ← fw, ← bw]
  linear_combination 2 * forward F * backward F * hexp

/-- One widest-strip proof at the origin yields the signs of all translates
and all narrower strips. -/
theorem full_strip_transport {B : ℝ} (h : ∀ F ∈ strip 0 B, 0 ≤ defect F)
    (a : ℝ) {b : ℝ} (hb : b ≤ B) (F : Band) (hf : F ∈ strip a b) :
    0 ≤ defect F := by
  have hz := translateRow_mem (-a) hf
  rw [add_neg_cancel] at hz
  have hw : translateRow (-a) F ∈ strip 0 B := by
    intro t ht
    apply hz
    exact fun ht' => ht ⟨ht'.1, by linarith [ht'.2]⟩
  exact (translateRow_defect (-a) F) ▸ h _ hw

namespace Cut

/-- Gram of the full joint polynomial residual in moment coordinates. -/
def fullResidual {b : ℝ} (c : Cut b) (a : ℝ) (p : Fin c.size → ℝ[X]) :
    Matrix (Fin c.size) (Fin c.size) ℝ :=
  responseGram a b fun i t => fullResponse (momentLifts a c.pos c.size i) t - (p i).eval t

theorem momentLift_entry {b : ℝ} (c : Cut b) (a : ℝ) (hb : b < Real.log 3)
    (i j : Fin c.size) :
    liftMatrix (momentLifts a c.pos c.size) i j =
      ∫ t in Icc a (a+b), row (momentLifts a c.pos c.size i) t *
        fullResponse (momentLifts a c.pos c.size j) t := by
  have hi : momentLifts a c.pos c.size i ∈ strip a b := normalizedPackets_mem a c.pos c.size _
  have hj : momentLifts a c.pos c.size j ∈ strip a b := normalizedPackets_mem a c.pos c.size _
  rw [liftMatrix, of_apply, fullResponse_rep hi hj hb]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hi t ht, zero_mul]

theorem momentLift_adjusted_symm {b : ℝ} (c : Cut b) (a : ℝ) (p : Fin c.size → ℝ[X]) :
    (liftMatrix (momentLifts a c.pos c.size) - c.fullResidual a p).IsSymm := by
  let L := momentLifts a c.pos c.size
  have hL : (liftMatrix L).IsSymm := Matrix.IsSymm.ext fun i j => swap_J (L j) (L i)
  have hR : (c.fullResidual a p).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    change (∫ t in Icc a (a+b), (fullResponse (L j) t - (p j).eval t) *
      (fullResponse (L i) t - (p i).eval t)) =
        ∫ t in Icc a (a+b), (fullResponse (L i) t - (p i).eval t) *
          (fullResponse (L j) t - (p j).eval t)
    simp only [mul_comm]
  exact hL.sub hR

set_option maxHeartbeats 2000000 in
/-- A certificate in any finite family of coordinates that spans the
ordinary moments. The lift family may be redundant. -/
theorem full_strip_of_span {b : ℝ} (c : Cut b) (a : ℝ) (hb : b < Real.log 3)
    {n : ℕ} (L : Fin n → Band) (hl : ∀ i, L i ∈ strip a b)
    (cover : ∀ y : Fin c.size → ℝ, ∃ x, momentsMap c.size (combination L x) = y)
    (p : Fin n → ℝ[X]) (hp : ∀ i, (p i).natDegree < c.size)
    (hm : (liftMatrix L - responseGram a b
      (fun i t => fullResponse (L i) t - (p i).eval t)).PosSemidef) :
    (c.matrix a).PosSemidef := by
  rw [matrix, matrix_iff]
  intro y
  obtain ⟨x, hx⟩ := cover y.val
  let F : ↥(strip a b) := ⟨combination L x,
    (strip a b).sum_mem fun i _ => (strip a b).smul_mem _ (hl i)⟩
  have hy : (c.read a).rangeRestrict F = y := Subtype.ext hx
  have hr (i : Fin n) : Continuous (fullResponse (L i)) := fullResponse_continuous _
  have rep (i : Fin n) (K : Band) (hk : K ∈ high a b c.size) :
      interaction K (L i) = ∫ t, row K t * fullResponse (L i) t :=
    fullResponse_rep hk.1 (hl i) hb
  have hlow := c.joint_lower a L (fun i => fullResponse (L i)) hr rep p hp x F rfl
  have hnonneg := hm.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, lift_value] at hnonneg
  change 0 ≤ (c.reduction a).reduced y
  rw [← hy]
  exact hnonneg.trans hlow

/-- A positive residual-adjusted matrix of the normalized lifts certifies
the sign on the whole strip. -/
theorem full_strip_of_joint {b : ℝ} (c : Cut b) (a : ℝ) (hb : b < Real.log 3)
    (p : Fin c.size → ℝ[X]) (hp : ∀ i, (p i).natDegree < c.size)
    (hm : (liftMatrix (momentLifts a c.pos c.size) - c.fullResidual a p).PosSemidef) :
    (c.matrix a).PosSemidef := by
  refine c.full_strip_of_span a hb (momentLifts a c.pos c.size)
    (fun _ => normalizedPackets_mem a c.pos c.size _) ?_ p hp hm
  intro y
  refine ⟨y, ?_⟩
  rw [combination_momentLifts, normalizedPackets_moments]

/-- The only supplied data here are a polynomial approximation and a box
for the adjusted matrix. The support, spanning and full mixed response
obligations are discharged independently of the box. -/
theorem full_strip_of_box {b : ℝ} (c : Cut b) (a : ℝ) (hb : b < Real.log 3)
    (p : Fin c.size → ℝ[X]) (hp : ∀ i, (p i).natDegree < c.size)
    {m : ℕ} {A E : GramBox.Mat c.size} {B : Matrix (Fin m) (Fin c.size) ℚ}
    {d : Fin c.size → ℚ} (hc : GramBox.check A E B d = true)
    (box : GramBox.Encloses A E (liftMatrix (momentLifts a c.pos c.size) - c.fullResidual a p)) :
    (c.matrix a).PosSemidef :=
  c.full_strip_of_joint a hb p hp
    (GramBox.sound hc (Matrix.isHermitian_iff_isSymm.mpr (c.momentLift_adjusted_symm a p)) box)

end Cut
end
end WeilF1.Geometry.Plane
