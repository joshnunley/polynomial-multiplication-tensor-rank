import EReplace
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


theorem corner {u v : ℕ} {k : Fin 11} (test : ∀ i : Fin 4, ∀ j : Fin 8,
    (if i.val+j.val = k.val then (1:F) else 0) = bit u i * bit v j) (x : A) (y : B) :
    prod x y k = tag u x * Right v y := by
  unfold tag
  rw [read_apply,read_apply]
  unfold prod conv
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  calc
    _ = (if i.val+j.val = k.val then (1:F) else 0) * x i * y j := by
      split <;> simp
    _ = _ := by rw [test]; ac_rfl

theorem unique_tag {u : ℕ} {i : I} (test : ∀ j : I, (∀ x : A, numbered j x = tag u x) → j = i) :
    ∀ j : I, numbered j = tag u → j = i := fun j h => test j (fun _ => by rw [h])

theorem Fixed.low {P : Program} (h : Fixed P) : P.V 1 = Right 1 :=
  h.rational (f:=tag 1) (k:=0) (corner (by decide +kernel)) (X 1) (Y 1)
    (by decide +kernel) (by decide +kernel) (unique_tag (by decide +kernel))

theorem Fixed.high {P : Program} (h : Fixed P) : P.V 8 = Right 128 :=
  h.rational (f:=tag 8) (k:=10) (corner (by decide +kernel)) (X 8) (Y 128)
    (by decide +kernel) (by decide +kernel) (unique_tag (by decide +kernel))

theorem Fixed.tight {P : Program} (h : Fixed P) {x : ℕ}
    (hx : X x ≠ 0) (hx' : tag 6 (X x) = 0) : P.Tight (X x) :=
  P.plane (i:=0) (j:=6) (by decide) (fun _ e => by rw [h]; exact e)
    (fun _ e => by rw [h]; exact e) hx hx'

theorem one_read (k : Fin 11) (w : C) : Probe (2^k.val) w = w k := by
  have eq : ∀ j k : Fin 11, bit (2^j.val) k = if j=k then 1 else 0 := by decide +kernel
  rw [read_apply]
  simp [eq]

theorem scalar {x m : ℕ} {k : Fin 11} (test : Check (2^k.val) x m) (y : B) :
    prod (X x) y k = Right m y := by rw [← one_read k (prod (X x) y), read_prod test]

end ElevenBound
end

#print axioms ElevenBound.Fixed.low
#print axioms ElevenBound.Fixed.high
#print axioms ElevenBound.Fixed.tight
#print axioms ElevenBound.scalar
