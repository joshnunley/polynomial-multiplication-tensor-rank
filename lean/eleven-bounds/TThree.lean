import EFour
import UBridge
namespace Pencil

/-- The length-q case of the shift bound, applied to three by nine. -/
theorem lower {r : ℕ} (h : r ∈ ExactShortProducts.costs 3 3 9) : 15 ≤ r :=
  ShiftSpace.edge_lower (m:=2) (n:=8) (K:=ZMod 3) h (ZMod.card 3).symm

theorem no_fourteen : 14 ∉ ExactShortProducts.costs 3 3 9 :=
  fun h => (by decide : ¬15 ≤ 14) (lower h)

theorem ternary_three : IsLeast (ExactShortProducts.costs 3 3 9) 15 :=
  ⟨ExactShortProducts.attainable rfl ElevenProducts.upper3_3,fun _ h => lower h⟩

theorem ternary_nine : IsLeast (ExactShortProducts.costs 3 9 3) 15 := by
  rw [ElevenBound.symmetry]
  exact ternary_three

end Pencil

#print axioms Pencil.lower
#print axioms Pencil.no_fourteen
#print axioms Pencil.ternary_three
#print axioms Pencil.ternary_nine
