import TQuot
import TLinear
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


set_option maxHeartbeats 3000000

theorem impossible (D : Circuit) : False := by
  obtain ⟨G,s,e⟩ := arrange D
  fin_cases s
  · exact G.no_factor (by rw [e]; exact linear0)
  · exact cleared G e ⟨3,59049,19683,9⟩ ⟨3,1,3,9⟩ (by decide +kernel)
  · exact cleared G e ⟨1,1,3,37⟩ ⟨1,110716,53533,65⟩ (by decide +kernel)
  · exact cleared G e ⟨1,1,3,46⟩ ⟨1,88573,34066,65⟩ (by decide +kernel)
  · exact G.no_factor (by rw [e]; exact linear4)
  · exact cleared G e ⟨1,48580,71641,26⟩ ⟨1,31297,69481,13⟩ (by decide +kernel)
  · exact cleared G e ⟨3,59049,19683,18⟩ ⟨3,110716,53533,65⟩ (by decide +kernel)
  · exact G.no_factor (by rw [e]; exact linear7)
  · exact G.no_factor (by rw [e]; exact linear8)
  · exact cleared G e ⟨1,88573,34066,37⟩ ⟨1,110716,53533,74⟩ (by decide +kernel)
  · exact cleared G e ⟨3,59049,19683,9⟩ ⟨3,88573,34066,65⟩ (by decide +kernel)
  · exact cleared G e ⟨1,24357,126217,71⟩ ⟨1,48580,71641,66⟩ (by decide +kernel)
  · exact cleared G e ⟨1,24357,126217,77⟩ ⟨1,31297,69481,66⟩ (by decide +kernel)

theorem no_fourteen : 14 ∉ ExactShortProducts.costs 3 3 9 := by
  rintro ⟨u,v,w,h⟩
  exact impossible ⟨u,v,fun i k => w i k,fun x y k => h x y k k.isLt⟩

theorem ternary_three : IsLeast (ExactShortProducts.costs 3 3 9) 15 := by
  refine ⟨ExactShortProducts.attainable rfl ElevenProducts.upper3_3,?_⟩
  intro r hr
  by_contra! lt
  exact no_fourteen (ElevenBound.pad_to hr (by omega))

theorem ternary_nine : IsLeast (ExactShortProducts.costs 3 9 3) 15 := by
  rw [ElevenBound.symmetry]
  exact ternary_three

end Pencil
end

#print axioms Pencil.impossible
#print axioms Pencil.no_fourteen
#print axioms Pencil.ternary_three
#print axioms Pencil.ternary_nine
