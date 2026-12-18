import TBasis
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {D : Circuit}
namespace Arrangement
variable (G : Arrangement D)

def Piece (i : Four) (y : B) :=
  ∀ j, j ∉ G.spare → G.owner j ≠ 3 → G.owner j ≠ i → D.v j y = 0

theorem split (y : B) : ∃ u v w, y = u + v + w ∧ G.Piece 0 u ∧ G.Piece 1 v ∧ w ∈ G.pair := by
  obtain ⟨u,hu⟩ := G.pick y 0
  obtain ⟨v,hv⟩ := G.pick y 1
  refine ⟨u,v,y-(u+v),by rw [add_sub_cancel],?_,?_,G.mem_pair.mpr ⟨?_,?_⟩⟩
  · exact fun j hj hn h0 => (hu j hj hn).trans (if_neg h0)
  · exact fun j hj hn h1 => (hv j hj hn).trans (if_neg h1)
  · intro j hj
    obtain ⟨a,b⟩ := G.mem_group.mp hj
    have f : G.owner j ≠ 3 := by rw [b]; decide
    rw [map_sub,map_add,hu j a f,hv j a f,b]
    simp
  · intro j hj
    obtain ⟨a,b⟩ := G.mem_group.mp hj
    have f : G.owner j ≠ 3 := by rw [b]; decide
    rw [map_sub,map_add,hu j a f,hv j a f,b]
    simp

theorem transfer {i : Four} {y : B} (h : G.Piece i y) :
    ∃ z ∈ G.pair, pack (G.x i) * pack y = pack (G.x 2) * pack z := by
  let a (j : I) := if G.owner j = 3 then D.u j (G.x i) * D.v j y / D.u j (G.x 2) else 0
  obtain ⟨z,hz⟩ := G.interpolate 2 a
  refine ⟨z,G.mem_pair.mpr ⟨?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨e,f⟩ := G.mem_group.mp hj
    rw [hz j e (by rw [f]; decide)]
    simp [a,f]
  · intro j hj
    obtain ⟨e,f⟩ := G.mem_group.mp hj
    rw [hz j e (by rw [f]; decide)]
    simp [a,f]
  rw [D.mul,D.mul]
  apply sum_congr rfl
  intro j _
  by_cases hs : j ∈ G.spare
  · simp [G.blank j hs]
  by_cases he : G.owner j = 3
  · have hn : G.owner j ≠ 2 := by rw [he]; decide
    have hn' := (G.active_iff 2 j).mpr ⟨hs,hn⟩
    rw [hz j hs hn]
    simp [a,he,mul_div_cancel₀ _ hn']
  have zero : D.u j (G.x i) * D.v j y = 0 := by
    by_cases e : G.owner j = i
    · rw [← e,G.zero,zero_mul]
    rw [h j hs he e,mul_zero]
  rw [zero]
  by_cases hc : G.owner j = 2
  · have hh : D.u j (G.x 2) = 0 := by rw [← hc,G.zero]
    rw [hh,zero_mul]
  rw [hz j hs hc]
  simp [a,he]

end Arrangement

end Pencil
end

#print axioms Pencil.Arrangement.split
#print axioms Pencil.Arrangement.transfer
