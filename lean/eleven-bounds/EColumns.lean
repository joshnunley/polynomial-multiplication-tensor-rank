import EBands
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


variable {P : Program}

theorem Fixed.lowY20 (h : Fixed P) {k} (hk : Tin k) :
    term P 7 k (Y 20) = prod (X 1) (Y 20) k ∧
    prod (X 2) (Y 20) k = rem P k (Y 20) + term P 7 k (Y 20) := by
  have f : P.V 1 (Y 20) = 0 := by rw [h.low]; decide +kernel
  have a := h.low1 hk (Y 20)
  have b := h.low2 hk (Y 20)
  simp only [term,f,(h.edge 3 (by decide +kernel)).1,(h.edge 5 (by decide +kernel)).1,
    (h.edge 2 (by decide +kernel)).1,zero_mul,zero_add,add_zero] at a b
  exact ⟨a.symm,b⟩

theorem Fixed.lowY40 (h : Fixed P) {k} (hk : Tin k) :
    term P 7 k (Y 40) = prod (X 1) (Y 40) k ∧
    prod (X 2) (Y 40) k = rem P k (Y 40) + term P 7 k (Y 40) := by
  have f : P.V 1 (Y 40) = 0 := by rw [h.low]; decide +kernel
  have a := h.low1 hk (Y 40)
  have b := h.low2 hk (Y 40)
  simp only [term,f,(h.edge 3 (by decide +kernel)).2,(h.edge 5 (by decide +kernel)).2,
    (h.edge 2 (by decide +kernel)).2,zero_mul,zero_add,add_zero] at a b
  exact ⟨a.symm,b⟩

theorem Fixed.lowcolumn (h : Fixed P) : P.W 7 1 = 0 ∧ P.W 7 2 = 1 := by
  have e := (h.lowY20 (k:=2) (.inr rfl)).1
  have f := (h.lowY20 (k:=1) (.inl rfl)).1
  rw [term,show prod (X 1) (Y 20) 2 = 1 by decide +kernel] at e
  rw [term,show prod (X 1) (Y 20) 1 = 0 by decide +kernel] at f
  have a := one_of_ne (show P.V 7 (Y 20) ≠ 0 by intro z; simp [z] at e)
  rw [a,one_mul] at f e
  exact ⟨f,e⟩

theorem Fixed.highY20 (h : Fixed P) {k} (hk : Top k) :
    term P 14 k (Y 20) = prod (X 8) (Y 20) k ∧
    prod (X 4) (Y 20) k = rem P k (Y 20) + term P 14 k (Y 20) := by
  have f : P.V 8 (Y 20) = 0 := by rw [h.high]; decide +kernel
  have a := h.high8 hk (Y 20)
  have b := h.high4 hk (Y 20)
  simp only [term,f,(h.edge 10 (by decide +kernel)).1,(h.edge 12 (by decide +kernel)).1,
    (h.edge 4 (by decide +kernel)).1,zero_mul,zero_add,add_zero] at a b
  exact ⟨a.symm,b⟩

theorem Fixed.highY40 (h : Fixed P) {k} (hk : Top k) :
    term P 14 k (Y 40) = prod (X 8) (Y 40) k ∧
    prod (X 4) (Y 40) k = rem P k (Y 40) + term P 14 k (Y 40) := by
  have f : P.V 8 (Y 40) = 0 := by rw [h.high]; decide +kernel
  have a := h.high8 hk (Y 40)
  have b := h.high4 hk (Y 40)
  simp only [term,f,(h.edge 10 (by decide +kernel)).2,(h.edge 12 (by decide +kernel)).2,
    (h.edge 4 (by decide +kernel)).2,zero_mul,zero_add,add_zero] at a b
  exact ⟨a.symm,b⟩

theorem Fixed.highcolumn (h : Fixed P) : P.W 14 9 = 0 ∧ P.W 14 8 = 1 := by
  have e := (h.highY40 (k:=8) (.inr rfl)).1
  have f := (h.highY40 (k:=9) (.inl rfl)).1
  rw [term,show prod (X 8) (Y 40) 8 = 1 by decide +kernel] at e
  rw [term,show prod (X 8) (Y 40) 9 = 0 by decide +kernel] at f
  have a := one_of_ne (show P.V 14 (Y 40) ≠ 0 by intro z; simp [z] at e)
  rw [a,one_mul] at f e
  exact ⟨f,e⟩

end ElevenBound
end

#print axioms ElevenBound.Fixed.lowcolumn
#print axioms ElevenBound.Fixed.highcolumn
