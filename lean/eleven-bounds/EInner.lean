import EReadout
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


variable {P : Program}

def Quiet (y : B) :=
  Right 1 y = 0 ∧ Right 128 y = 0 ∧ prod (X 6) y 1 = 0 ∧ prod (X 6) y 9 = 0

instance (y : B) : Decidable (Quiet y) := by unfold Quiet; infer_instance

def key (P : Program) (k : Fin 11) (y : B) :=
  dot (slots P 2 4 y) (P.W 2 k) (P.W 4 k)

theorem Fixed.inside (h : Fixed P) {y : B} (q : Quiet y) :
    key P 1 y = prod (X 1) y 1 ∧ key P 9 y = prod (X 8) y 9 := by
  have a := h.low1 (k:=1) (.inl rfl) y
  have b := h.high8 (k:=9) (.inl rfl) y
  have c := h.low6 (k:=1) (.inl rfl) y
  have d := h.high6 (k:=9) (.inl rfl) y
  rw [q.2.2.1] at c
  rw [q.2.2.2] at d
  simp only [term,h.low,h.high,h.lowcolumn.1,h.highcolumn.1,q.1,q.2.1,
    zero_mul,mul_zero,zero_add] at a b
  rw [a,b]
  exact ⟨cancel_eq c.symm,cancel_eq d.symm⟩

theorem Fixed.keys (h : Fixed P) :
    Full (slots P 2 4 (Y 2)) (slots P 2 4 (Y 64)) ∧
    Full (P.W 2 1,P.W 4 1) (P.W 2 9,P.W 4 9) := by
  obtain ⟨a,b⟩ := h.inside (y:=Y 2) (by decide +kernel)
  obtain ⟨c,d⟩ := h.inside (y:=Y 64) (by decide +kernel)
  have a' : key P 1 (Y 2) = 1 := a.trans (by decide +kernel)
  have b' : key P 9 (Y 2) = 0 := b.trans (by decide +kernel)
  have c' : key P 1 (Y 64) = 0 := c.trans (by decide +kernel)
  have d' : key P 9 (Y 64) = 1 := d.trans (by decide +kernel)
  unfold key at a' b' c' d'
  exact ⟨full a' c' b' d',Full.rows a' c' b' d'⟩

theorem Fixed.inner_low (h : Fixed P) (y : B) :
    prod (X 2) y 1 = term P 2 1 y + term P 3 1 y := by
  rw [h.low2 (k:=1) (.inl rfl), (h.flat y).1]
  simp [term,h.lowcolumn.1]

theorem Fixed.inner_high (h : Fixed P) (y : B) :
    prod (X 4) y 9 = term P 4 9 y + term P 12 9 y := by
  rw [h.high4 (k:=9) (.inl rfl), (h.flat y).2]
  simp [term,h.highcolumn.1]

theorem Fixed.units (h : Fixed P) : P.W 3 1 = 1 ∧ P.W 12 9 = 1 := by
  constructor
  · apply one_of_ne
    intro no
    have vanish {y : B} (hy : prod (X 2) y 1 = 0) : dot (slots P 2 4 y) (P.W 2 1) 0 = 0 := by
      simpa only [dot,slots,term,no,hy,mul_zero] using (h.inner_low y).symm
    have e := h.keys.1.erase (vanish (by decide +kernel)) (vanish (by decide +kernel))
    have hz := h.inner_low (Y 1)
    rw [show prod (X 2) (Y 1) 1 = 1 by decide +kernel] at hz
    simp [term,e.1,no] at hz
  · apply one_of_ne
    intro no
    have vanish {y : B} (hy : prod (X 4) y 9 = 0) : dot (slots P 2 4 y) 0 (P.W 4 9) = 0 := by
      simpa only [dot,slots,term,no,hy,mul_zero,zero_add,add_zero] using (h.inner_high y).symm
    have e := h.keys.1.erase (vanish (by decide +kernel)) (vanish (by decide +kernel))
    have hz := h.inner_high (Y 128)
    rw [show prod (X 4) (Y 128) 9 = 1 by decide +kernel] at hz
    simp [term,e.2,no] at hz

end ElevenBound
end

#print axioms ElevenBound.Fixed.inside
#print axioms ElevenBound.Fixed.keys
#print axioms ElevenBound.Fixed.units
