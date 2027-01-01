import ArakelovHodge.IntegerCut
import ArakelovHodge.StrictStrip

open WeilF1 WeilF1.Geometry.Plane Matrix

namespace TestBox

def A : GramBox.Mat 2 := !![2,1;1,2]
def G : Matrix (Fin 1) (Fin 2) ℚ := !![1,1]
def radius (r : ℚ) : GramBox.Mat 2 := Matrix.of fun _ _ => r

-- The full error budget can be spent. Equality may leave a null vector.
example : GramBox.check A (radius (1/2)) G (fun _ => 1) = true := by decide +kernel
example : GramBox.check A (radius (51/100)) G (fun _ => 1) = false := by decide +kernel
example : GramBox.check A (radius (-1/100)) G (fun _ => 1) = false := by decide +kernel
example : GramBox.check (radius 1) 0 G (fun _ => 0) = true := by decide +kernel
example : GramBox.check !![1,2;2,1] 0 G (fun _ => 0) = false := by decide +kernel

example {M : Matrix (Fin 2) (Fin 2) ℝ} (hs : M.IsHermitian)
    (he : GramBox.Encloses A (radius (1/2)) M) : M.PosSemidef :=
  GramBox.sound (B := G) (d := fun _ => 1) (by decide +kernel) hs he

end TestBox

-- Width 1/64 works at all locations and for any valid moment cutoff.
example (a : ℝ) : ((explicitCut (by norm_num : (0:ℝ) < 1/64)).matrix a).PosDef :=
  Cut.short_posDef _ _ le_rfl

-- The growth estimate includes the constant polynomial.
example (b : ℝ) : (iterateCut b 0).natDegree = 0 := by simp [iterateCut]

example : stepCap 1 = 696 := by decide
example : stepCap 2 = 8712 := by decide
