import EColumns
import ETwo
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


theorem Fixed.entry {P : Program} (h : Fixed P) :
    rem P 1 (Y 20) = 0 ∧ rem P 1 (Y 40) = 0 ∧
    rem P 2 (Y 20) = 1 ∧ rem P 2 (Y 40) = 0 ∧
    rem P 9 (Y 20) = 0 ∧ rem P 9 (Y 40) = 0 ∧
    rem P 8 (Y 20) = 0 ∧ rem P 8 (Y 40) = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨a,b⟩ := h.lowY20 (k:=1) (.inl rfl)
    rw [a,show prod (X 1) (Y 20) 1 = 0 by decide +kernel,
      show prod (X 2) (Y 20) 1 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.lowY40 (k:=1) (.inl rfl)
    rw [a,show prod (X 1) (Y 40) 1 = 0 by decide +kernel,
      show prod (X 2) (Y 40) 1 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.lowY20 (k:=2) (.inr rfl)
    rw [a,show prod (X 1) (Y 20) 2 = 1 by decide +kernel,
      show prod (X 2) (Y 20) 2 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.lowY40 (k:=2) (.inr rfl)
    rw [a,show prod (X 1) (Y 40) 2 = 0 by decide +kernel,
      show prod (X 2) (Y 40) 2 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.highY20 (k:=9) (.inl rfl)
    rw [a,show prod (X 8) (Y 20) 9 = 0 by decide +kernel,
      show prod (X 4) (Y 20) 9 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.highY40 (k:=9) (.inl rfl)
    rw [a,show prod (X 8) (Y 40) 9 = 0 by decide +kernel,
      show prod (X 4) (Y 40) 9 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.highY20 (k:=8) (.inr rfl)
    rw [a,show prod (X 8) (Y 20) 8 = 0 by decide +kernel,
      show prod (X 4) (Y 20) 8 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)
  · obtain ⟨a,b⟩ := h.highY40 (k:=8) (.inr rfl)
    rw [a,show prod (X 8) (Y 40) 8 = 1 by decide +kernel,
      show prod (X 4) (Y 40) 8 = 0 by decide +kernel] at b
    exact (cancel_eq b.symm)

theorem Fixed.flat {P : Program} (h : Fixed P) (y : B) : rem P 1 y = 0 ∧ rem P 9 y = 0 := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := h.entry
  have hfull : Full (slots P 0 6 (Y 20)) (slots P 0 6 (Y 40)) :=
    full (a:=P.W 0 2) (b:=P.W 6 2) (c:=P.W 0 8) (d:=P.W 6 8) c d g k
  obtain ⟨i,j⟩ := hfull.erase (a:=P.W 0 1) (b:=P.W 6 1) a b
  obtain ⟨m,n⟩ := hfull.erase (a:=P.W 0 9) (b:=P.W 6 9) e f
  simp [rem,term,i,j,m,n]

end ElevenBound
end

#print axioms ElevenBound.Fixed.entry
#print axioms ElevenBound.Fixed.flat
