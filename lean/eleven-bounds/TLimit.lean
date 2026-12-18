import TLarge
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {D : Circuit}
namespace Arrangement
variable (G : Arrangement D)

def away := G.group 2 ∪ G.group 3

theorem away_size : G.away.card ≤ 6 := by
  have e := card_union_le (G.group 2) (G.group 3)
  rw [G.group_size,G.group_size] at e
  exact e

theorem away_zero {y : B} (h : y ∈ G.pair) {i : I} (hi : i ∉ G.spare) (ha : i ∉ G.away) :
    D.v i y = 0 := by
  obtain ⟨a,b⟩ := G.mem_pair.mp h
  have hh : G.owner i = 0 ∨ G.owner i = 1 ∨ G.owner i = 2 ∨ G.owner i = 3 := by
    exact (show ∀ z : Four, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 by decide) _
  rcases hh with h|h|h|h
  · exact a i (G.mem_group.mpr ⟨hi,h⟩)
  · exact b i (G.mem_group.mpr ⟨hi,h⟩)
  · exact False.elim (ha (mem_union_left _ (G.mem_group.mpr ⟨hi,h⟩)))
  · exact False.elim (ha (mem_union_right _ (G.mem_group.mpr ⟨hi,h⟩)))

theorem limit (s : Finset I)
    (h : ∀ y ∈ G.pair, ∀ i ∉ s, D.v i y = 0) :
    finrank F (more (more (room G.pair))) ≤ s.card := by
  let S := s.image (fun i => pack (D.w i))
  let U : Space := Submodule.span F (S : Set Pol)
  have f : FiniteDimensional F U := FiniteDimensional.span_of_finite _ S.finite_toSet
  have upper : finrank F U ≤ s.card := by
    have hh : finrank F U ≤ S.card := by
      simpa [U] using finrank_span_le_card (R:=F) (S : Set Pol)
    exact hh.trans card_image_le
  apply le_trans _ upper
  apply Submodule.finrank_mono
  apply small_growth
  intro x y hy
  rw [D.mul]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ s
  · exact U.smul_mem _ (Submodule.subset_span
      (show pack (D.w i) ∈ (S : Set Pol) from mem_image_of_mem _ hi))
  simp [h y hy i hi]

theorem no_factor (h : HasFactor G.x) : False := by
  have size := card_union_le G.spare G.away
  rw [G.count] at size
  have hh := G.away_size
  have le := G.limit (G.spare ∪ G.away) (by
    intro y hy i hi
    exact G.away_zero hy (fun h => hi (mem_union_left _ h)) (fun h => hi (mem_union_right _ h)))
  have lo := G.nine h
  omega

theorem survives : ∃ y ∈ G.pair, ¬zeroOn (D:=D) G.spare y := by
  by_contra! no
  have le := G.limit G.away (by
    intro y hy i hi
    by_cases hs : i ∈ G.spare
    · exact no y hy i hs
    exact G.away_zero hy hs hi)
  have lo := G.seven
  have hh := G.away_size
  omega

end Arrangement

end Pencil
end

#print axioms Pencil.Arrangement.limit
#print axioms Pencil.Arrangement.no_factor
#print axioms Pencil.Arrangement.survives
