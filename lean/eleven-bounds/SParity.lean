import SDense
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

def dot (p : ℕ) : V e →ₗ[F] F where
  toFun y := ∑ i : Fin e, bit p i.val * y i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_left_comm]

@[simp] theorem dot_unit (p : ℕ) (i : Fin e) : dot p (MixedSlots.monomial e i) = bit p i := by
  simp [dot,MixedSlots.monomial]

theorem detects {p : ℕ} (hp : p ≠ 0) (le : p < 2^e) : ∃ y : V e, dot p y ≠ 0 := by
  by_contra! h
  have he : read e p = read e 0 := by
    funext j
    simpa only [dot_unit,read,bit_zero] using h (MixedSlots.monomial e j)
  exact hp (read_injective le (Nat.two_pow_pos e) he)

def parity (x : ℕ) : Bool :=
  let y := x ^^^ (x >>> 8)
  let z := y ^^^ (y >>> 4)
  let w := z ^^^ (z >>> 2)
  (w ^^^ (w >>> 1)).testBit 0

theorem bit_shift (x i j : ℕ) : bit (x >>> i) j = bit x (i+j) := by
  simp [bit,Nat.testBit_shiftRight]

theorem parity_val (x : ℕ) : (if parity x then (1:F) else 0) = ∑ i : Fin 16, bit x i.val := by
  let y := x ^^^ (x >>> 8)
  let z := y ^^^ (y >>> 4)
  let w := z ^^^ (z >>> 2)
  change bit (w ^^^ (w >>> 1)) 0 = _
  simp only [w,z,y,bit_xor,bit_shift,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ,Nat.reduceAdd]
  abel

theorem bit_and (p x i : ℕ) : bit (p &&& x) i = bit p i * bit x i := by
  simp only [bit,Nat.testBit_and]
  cases p.testBit i <;> cases x.testBit i <;> simp

theorem dot_eq {p : ℕ} (hp : p < 2^e) (le : e ≤ 16) (x : ℕ) :
    dot p (read e x) = if parity (p &&& x) then 1 else 0 := by
  rw [parity_val]
  change ∑ i : Fin e, bit p i.val * bit x i.val = _
  simp_rw [bit_and]
  rw [Fin.sum_univ_eq_sum_range (fun i => bit p i * bit x i),
    Fin.sum_univ_eq_sum_range (fun i => bit p i * bit x i)]
  apply sum_subset (range_mono le)
  intro j _ hj
  have he := Nat.le_of_not_lt (mt mem_range.mpr hj)
  simp [bit,Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) he))]

end Six
end

#print axioms Six.detects
#print axioms Six.parity_val
#print axioms Six.dot_eq
