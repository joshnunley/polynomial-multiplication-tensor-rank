import ESpecial
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


theorem special_kill {u v : B} (hu : Special u) (hv : Special v) (hne : u ≠ v)
    (l : R) (h : l u = 0) (g : l v = 0) : l (Y 20) = 0 ∧ l (Y 40) = 0 := by
  have eq : l (Y 60) = l (Y 20) + l (Y 40) := by
    rw [← map_add,show Y 60 = Y 20 + Y 40 by decide +kernel]
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | exact False.elim (hne rfl) | simp_all

def Edge (j : I) := numbered j (X 6) ≠ 0 ∧ j ≠ 11 ∧ j ≠ 13
instance (j : I) : Decidable (Edge j) := by unfold Edge; infer_instance

theorem Fixed.edge {P : Program} (h : Fixed P) (j : I) (hj : Edge j) :
    P.V j (Y 20) = 0 ∧ P.V j (Y 40) = 0 := by
  have ht := h.tight (x:=6) (by decide +kernel) (by decide +kernel)
  obtain ⟨u,hu,eu⟩ := P.single ht (i:=11) (by rw [h]; decide +kernel)
  obtain ⟨v,hv,ev⟩ := P.single ht (i:=13) (by rw [h]; decide +kernel)
  have a : P.V 11 u = 1 := eu 11 (by rw [h]; decide +kernel)
  have b : P.V 13 v = 1 := ev 13 (by rw [h]; decide +kernel)
  have c : P.V 11 v = 0 := ev 11 (by rw [h]; decide +kernel)
  have su := special_preimage (h.cross (Or.inl rfl)) hu (by intro e; simp [e] at a)
  have sv := special_preimage (h.cross (Or.inr rfl)) hv (by intro e; simp [e] at b)
  have ne : u ≠ v := by intro e; rw [e,c] at a; exact zero_ne_one a
  have active : P.U j (X 6) ≠ 0 := by rw [h]; exact hj.1
  exact special_kill su sv ne _ ((eu j active).trans (if_neg hj.2.1))
    ((ev j active).trans (if_neg hj.2.2))

end ElevenBound
end

#print axioms ElevenBound.special_kill
#print axioms ElevenBound.Fixed.edge
