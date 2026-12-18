import MixedSlots

/-! A lifting test for bilinear programs. One specified first factor
consumes one product. Check the other products on a hyperplane, then
check that a rank-at-most-one correction works on one missing input. -/

namespace HyperplaneLift

open ShortProducts TightImages TightTables MixedSlots Finset

variable {K : Type*} [Field K] {a b r : ℕ}

def part (U : Fin r → Form K a) (V : Fin r → Form K b) (W : Fin r → ℕ → K)
    (x : Vec K a) (y : Vec K b) (k : ℕ) :=
  ∑ i, U i x * V i y * W i k

def Fits (b r : ℕ) (q : Form K a) (p : Vec K a) : Prop :=
  ∃ (U : Fin r → Form K a) (V : Fin r → Form K b) (W : Fin r → ℕ → K)
    (v : Form K b) (w : ℕ → K),
    (∀ x, q x = 0 → ∀ y k, k < a+b-1 → conv x y k = part U V W x y k) ∧
    (∀ y k, k < a+b-1 → conv p y k = v y * w k + part U V W p y k)

def Has (b r : ℕ) (q : Form K a) : Prop :=
  ∃ (U : Fin (r+1) → Form K a) (V : Fin (r+1) → Form K b) (W : Fin (r+1) → ℕ → K),
    Scheme U V W ∧ ∃ i, U i = q

theorem remove (q : Form K a) (p : Vec K a) (unit : q p = 1)
    (h : Has b r q) : Fits b r q p := by
  obtain ⟨U,V,W,h,i,eq⟩ := h
  refine ⟨U ∘ i.succAbove, V ∘ i.succAbove, W ∘ i.succAbove, V i, W i, ?_, ?_⟩
  · intro x hx y k hk
    rw [h x y k hk, Fin.sum_univ_succAbove _ i, eq, hx, zero_mul, zero_mul, zero_add]
    rfl
  · intro y k hk
    rw [h p y k hk, Fin.sum_univ_succAbove _ i, eq, unit, one_mul]
    rfl

theorem extend (q : Form K a) (p : Vec K a) (unit : q p = 1)
    (h : Fits b r q p) : Has b r q := by
  obtain ⟨U,V,W,v,w,ker,extra⟩ := h
  refine ⟨Fin.cons q U, Fin.cons v V, Fin.cons w W, ?_, 0, by simp⟩
  intro x y k hk
  have hp : q (x - q x • p) = 0 := by simp [unit]
  have e := ker _ hp y k hk
  have lin : conv (x - q x • p) y k = conv x y k - q x * conv p y k := by
    simp only [conv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split <;> simp [sub_mul, mul_assoc]
  have lin' : part U V W (x - q x • p) y k = part U V W x y k - q x * part U V W p y k := by
    simp only [part, map_sub, map_smul, smul_eq_mul, mul_sum, sub_mul, mul_assoc,
      sum_sub_distrib]
  rw [lin, lin', extra y k hk, mul_add, ← sub_sub] at e
  have g := congrArg (· + q x * part U V W p y k) e
  simp only [sub_add_cancel] at g
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_succ, Fin.cons_zero, mul_assoc]
  exact (sub_eq_iff_eq_add.mp g).trans (by simp [part, add_comm, mul_assoc])

theorem exact_test (q : Form K a) (p : Vec K a) (unit : q p = 1) :
    Has b r q ↔ Fits b r q p := ⟨remove q p unit, extend q p unit⟩

#print axioms exact_test

end HyperplaneLift
