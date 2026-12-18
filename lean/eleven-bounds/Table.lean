import FiveSeven
import SBridge
import TThree
import DTernary

/- Exact status of the twelve unordered splits. The two finite
   exclusions on the right side of boundary are external to Lean. -/
namespace ElevenTable
open ExactShortProducts

def Checked : Prop :=
  IsLeast (costs 2 1 11) 11 ∧ IsLeast (costs 2 2 10) 15 ∧
  IsLeast (costs 2 3 9) 17 ∧ IsLeast (costs 2 4 8) 17 ∧
  IsLeast (costs 3 1 11) 11 ∧ IsLeast (costs 3 2 10) 14 ∧
  IsLeast (costs 3 3 9) 15 ∧ IsLeast (costs 3 4 8) 15 ∧
  IsLeast (costs 3 5 7) 15 ∧ IsLeast (costs 3 6 6) 15

theorem ten : Checked :=
  ⟨binary_one, binary_two, binary_three, ElevenBound.binary_four,
    ternary_one, ternary_two, Pencil.ternary_three, Disp.ternary_four,
    Disp.ternary_five, Disp.ternary_six⟩

def All : Prop := Checked ∧
  IsLeast (costs 2 5 7) 18 ∧ IsLeast (costs 2 6 6) 17

theorem boundary : All ↔ ¬FiveSeven.threeLifts ∧ ¬Six.Completion := by
  exact ⟨fun h => ⟨FiveSeven.boundary.mp h.2.1, Six.square_boundary.mp h.2.2⟩,
    fun h => ⟨ten, FiveSeven.boundary.mpr h.1, Six.square_boundary.mpr h.2⟩⟩

end ElevenTable
#print axioms ElevenTable.ten
#print axioms ElevenTable.boundary
