import ArakelovHodge.Tangential

/-!
# N6. Bending of a Connes–Consani binomial

Use exponents with 0 < q < 1, so tropical addition is minimum. In (56)
of arXiv:1502.05580v1 the left action shifts the exponent by
(1+t) exp(x) n and the right action by m. We use the sum of those
two monomials and take the left slope minus the right slope at t = 0.
This choice of real-valued local multiplicity is an additional model.
-/

open Real Filter Topology
namespace WeilF1.Geometry.Germ
noncomputable section

def corner (a b t : ℝ) := min ((1 + t) * a) b

def fan (x : ℝ) (n m : ℕ) := corner (exp x * n) m

def bend (F : ℝ → ℝ) (t : ℝ) := (2 * F 0 - F (-t) - F t) / t

def HasOrder (F : ℝ → ℝ) (c : ℝ) := Tendsto (bend F) (𝓝[>] 0) (𝓝 c)

def order (F : ℝ → ℝ) := limUnder (𝓝[>] 0) (bend F)

theorem HasOrder.value {F : ℝ → ℝ} {c : ℝ} (h : HasOrder F c) : order F = c :=
  Filter.Tendsto.limUnder_eq h

/-- Equivalence of local equations up to an affine summand near zero. -/
def ModAffine (F G : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), F t = G t + (a + b * t)

theorem ModAffine.refl (F : ℝ → ℝ) : ModAffine F F :=
  ⟨0, 0, by simp⟩

theorem ModAffine.symm {F G : ℝ → ℝ} (h : ModAffine F G) : ModAffine G F := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨-a, -b, ?_⟩
  filter_upwards [h] with t ht
  rw [ht]
  ring

theorem ModAffine.trans {F G H : ℝ → ℝ} (h : ModAffine F G) (k : ModAffine G H) :
    ModAffine F H := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨c, d, k⟩ := k
  refine ⟨a+c, b+d, ?_⟩
  filter_upwards [h, k] with t ht kt
  rw [ht, kt]
  ring

theorem ModAffine.bend_eq {F G : ℝ → ℝ} (h : ModAffine F G) :
    bend F =ᶠ[𝓝[>] 0] bend G := by
  obtain ⟨a, b, h⟩ := h
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (continuousAt_id (x := (0 : ℝ))).neg)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, hn.eventually h] with t ht hnt
  unfold bend
  rw [h.self_of_nhds, ht, hnt]
  ring

theorem ModAffine.transport {F G : ℝ → ℝ} {c : ℝ} (h : ModAffine F G) (hc : HasOrder F c) :
    HasOrder G c := Filter.Tendsto.congr' h.bend_eq hc

/-- Off a tie the same monomial wins on a whole neighbourhood. -/
theorem corner_miss {a b : ℝ} (hne : a ≠ b) : HasOrder (corner a b) 0 := by
  have hm : ModAffine (corner a b) (fun _ => 0) := by
    have hc : Continuous (fun t : ℝ => (1 + t) * a) := by fun_prop
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨a, a, ?_⟩
      have ht : ∀ᶠ t in 𝓝 (0 : ℝ), (1+t)*a < b :=
        (isOpen_lt hc continuous_const).mem_nhds (by simpa using h)
      filter_upwards [ht] with t ht
      rw [corner, min_eq_left ht.le]
      ring
    · refine ⟨b, 0, ?_⟩
      have ht : ∀ᶠ t in 𝓝 (0 : ℝ), b < (1+t)*a :=
        (isOpen_lt continuous_const hc).mem_nhds (by simpa using h)
      filter_upwards [ht] with t ht
      simp [corner, min_eq_right ht.le]
  apply hm.symm.transport
  simpa [HasOrder, bend] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))

theorem bend_hit {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    bend (corner a a) t = a := by
  have hl : (1 + -t) * a ≤ a := by nlinarith
  have hr : a ≤ (1 + t) * a := by nlinarith
  simp only [bend, corner, add_zero, one_mul, min_self, min_eq_left hl, min_eq_right hr]
  rw [div_eq_iff ht.ne']
  ring

theorem fan_hit {x : ℝ} {n m : ℕ} (hm : 0 < m) (hx : exp x * n = m) :
    HasOrder (fan x n m) m := by
  rw [fan, hx]
  unfold HasOrder
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (bend_hit (by exact_mod_cast hm) ht).symm

theorem fan_miss {x : ℝ} {n m : ℕ} (hx : exp x * n ≠ m) :
    HasOrder (fan x n m) 0 := corner_miss hx

/-- The normalized contact is independent of the chosen common multiple. -/
def contact (x : ℝ) (n m : ℕ) := order (fan x n m) / m

theorem contact_eq {x : ℝ} {n m : ℕ} (hm : 0 < m) :
    contact x n m = if exp x * n = m then 1 else 0 := by
  unfold contact
  split_ifs with hx
  · rw [(fan_hit hm hx).value, div_self (by positivity)]
  · rw [(fan_miss hx).value, zero_div]

end
end WeilF1.Geometry.Germ
