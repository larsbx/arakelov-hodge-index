import ArakelovHodge.N6Witness
import ArakelovHodge.N6Check
namespace WeilF1.LogarithmicMoments.Table
open FirstReturnArithmetic

theorem even_cells (i j : Fin 17) :
    CellWitness (density p q r (.inl i) (.inl j)) (Even.exactQ i j) := by
  rw [← checkEven i j]
  exact cell_witness _ _

theorem odd_cells (i j : Fin 16) :
    CellWitness (density p q r (.inr i) (.inr j)) (Odd.exactQ i j) := by
  rw [← checkOdd i j]
  exact cell_witness _ _

theorem blocks :
    GramBox.Encloses Even.center Even.radii
      ((adjusted p q r).submatrix (Sum.inl : Fin 17 → Modes) Sum.inl) ∧
    GramBox.Encloses Odd.center Odd.radii
      ((adjusted p q r).submatrix (Sum.inr : Fin 16 → Modes) Sum.inr) :=
  exact_enclosures (fun i j => (low_entry i j).1) (fun i j => (residual_entry i j).1)
    even_cells odd_cells

end WeilF1.LogarithmicMoments.Table
