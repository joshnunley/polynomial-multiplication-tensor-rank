import TThree
import UBridge
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open ExactShortProducts

theorem lower {r m n : ℕ} (h : m+n=10) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hr : r ∈ costs 3 (m+1) (n+1)) : 15 ≤ r := by
  obtain ⟨_,_,_,g⟩ := ShiftSpace.coefficients (K:=ZMod 3) (m:=m) (n:=n) hr
  exact ShiftSpace.ternary_bound g (ZMod.card 3) hm hn h

theorem no_fourteen {m n : ℕ} (h : m+n=10) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    14 ∉ costs 3 (m+1) (n+1) := by
  intro r
  have := lower h hm (by omega) r
  omega

theorem minimal {m n : ℕ} (h : m+n=10) (hm : 3 ≤ m) (hn : 5 ≤ n)
    (u : 15 ∈ costs 3 (m+1) (n+1)) : IsLeast (costs 3 (m+1) (n+1)) 15 := by
  exact ⟨u,fun _ hr => lower h hm (by omega) hr⟩

theorem ternary_four : IsLeast (costs 3 4 8) 15 :=
  minimal (m:=3) (n:=7) rfl le_rfl (by decide) (attainable rfl ElevenProducts.upper3_4)

theorem ternary_five : IsLeast (costs 3 5 7) 15 :=
  minimal (m:=4) (n:=6) rfl (by decide) (by decide) (attainable rfl ElevenProducts.upper3_5)

theorem ternary_six : IsLeast (costs 3 6 6) 15 :=
  minimal (m:=5) (n:=5) rfl (by decide) le_rfl (attainable rfl ElevenProducts.upper3_6)

theorem ternary_seven : IsLeast (costs 3 7 5) 15 := by
  rw [ElevenBound.symmetry]
  exact ternary_five

theorem ternary_eight : IsLeast (costs 3 8 4) 15 := by
  rw [ElevenBound.symmetry]
  exact ternary_four

end Disp
end

#print axioms Disp.lower
#print axioms Disp.no_fourteen
#print axioms Disp.ternary_four
#print axioms Disp.ternary_five
#print axioms Disp.ternary_six
#print axioms Disp.ternary_seven
#print axioms Disp.ternary_eight
