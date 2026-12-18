import EInner
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


variable {P : Program}
def Middle (y : B) :=
  Quiet y ∧ prod (X 1) y 1 = 0 ∧ prod (X 8) y 9 = 0 ∧
  prod (X 2) y 1 = 0 ∧ prod (X 4) y 9 = 0 ∧
  prod (X 2) y 2 = 0 ∧ prod (X 4) y 8 = 0 ∧ prod (X 6) y 2 = 0 ∧ prod (X 6) y 8 = 0

instance (y : B) : Decidable (Middle y) := by unfold Middle; infer_instance

theorem Fixed.residual (h : Fixed P) {y : B} (m : Middle y) :
    rem P 2 y = prod (X 1) y 2 ∧ rem P 8 y = prod (X 8) y 8 := by
  obtain ⟨q,a,b,c,d,e,f,v,w⟩ := m
  obtain ⟨g,i⟩ := h.inside q
  have hk := h.keys.2.kernel (s:=slots P 2 4 y) (g.trans a) (i.trans b)
  have hz : P.V 2 y = 0 := congrArg Prod.fst hk
  have hw : P.V 4 y = 0 := congrArg Prod.snd hk
  have hv : P.V 3 y = 0 := by
    simpa only [c,term,hz,h.units.1,zero_mul,zero_add,mul_one] using (h.inner_low y).symm
  have hu : P.V 12 y = 0 := by
    simpa only [d,term,hw,h.units.2,zero_mul,zero_add,mul_one] using (h.inner_high y).symm
  have n := h.low2 (k:=2) (.inr rfl) y
  have l := h.high4 (k:=8) (.inr rfl) y
  have p := h.low1 (k:=2) (.inr rfl) y
  have r := h.high8 (k:=8) (.inr rfl) y
  have t := h.low6 (k:=2) (.inr rfl) y
  have u := h.high6 (k:=8) (.inr rfl) y
  simp only [e,f,hz,hw,hv,hu,term,h.low,h.high,q.1,q.2.1,zero_mul,zero_add,add_zero]
    at n l p r t u
  rw [← t,v,add_zero] at p
  rw [← u,w,add_zero] at r
  rw [p,r]
  exact ⟨cancel_eq n.symm,cancel_eq l.symm⟩

theorem Fixed.full_residual (h : Fixed P) :
    Full (slots P 0 6 (Y 28)) (slots P 0 6 (Y 56)) := by
  obtain ⟨a,b⟩ := h.residual (y:=Y 28) (by decide +kernel)
  obtain ⟨c,d⟩ := h.residual (y:=Y 56) (by decide +kernel)
  exact full (a:=P.W 0 2) (b:=P.W 6 2) (c:=P.W 0 8) (d:=P.W 6 8)
    (a.trans (by decide +kernel)) (c.trans (by decide +kernel))
    (b.trans (by decide +kernel)) (d.trans (by decide +kernel))

end ElevenBound
end

#print axioms ElevenBound.Fixed.residual
#print axioms ElevenBound.Fixed.full_residual
