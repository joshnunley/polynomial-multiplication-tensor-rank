import TightTables

/-! A forced mixed slot and an application to a non-square polynomial
product. The hypothesis of the last theorem isolates what is left to prove. -/

namespace MixedSlots

open ShortProducts TightImages TightTables Finset
open scoped Classical

variable {a b d r : ℕ}

theorem cross (U : Fin r → Form F a) (x y t : Vec F a)
    (exp : 2*r < weight U x + weight U y + weight U (x+y) + 2*weight U t) :
    ∃ i, U i t ≠ 0 ∧ (U i x ≠ 0 ∨ U i y ≠ 0) := by
  by_contra! no
  have step (i : Fin r) :
      nz (U i x) + nz (U i y) + nz (U i (x+y)) + 2*nz (U i t) ≤ 2 := by
    by_cases h : U i t = 0
    · have g : ∀ u v : F, nz u + nz v + nz (u+v) ≤ 2 := by
        have even : ∀ a b : F, a+b+(a+b)+0 = 0 := by decide +kernel
        intro a b
        have z : nz (0 : F) = 0 := by simp [nz]
        simpa only [z, add_zero] using four_bits a b (a+b) 0 (even a b) (by simp)
      have z : nz (0 : F) = 0 := by simp [nz]
      simpa only [map_add, h, z, mul_zero, add_zero] using g (U i x) (U i y)
    obtain ⟨e,f⟩ := no i h
    simp [nz,e,f,h]
  have total := sum_le_sum (s := univ) fun i _ => step i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  unfold weight at exp
  omega

/-- Five contraction demands at four inputs can force a particular class
of first factors, even without global equality in the counting bound. -/
theorem forced {T : Problem F a b d} {U : Fin r → Form F a}
    {V : Fin r → Form F b} {W : Fin r → Vec F d}
    (h : Computes T U V W) {x y t : Vec F a}
    (hx : Function.Injective (T x)) (hy : Function.Injective (T y))
    (hxy : Function.Injective (T (x+y))) (ht : Function.Injective (T t))
    (cheap : 2*r < 5*b) : ∃ i, U i t ≠ 0 ∧ (U i x ≠ 0 ∨ U i y ≠ 0) := by
  exact cross U x y t (by
    have := demand h hx
    have := demand h hy
    have := demand h hxy
    have := demand h ht
    omega)

def mixed (f : Form F 5) : Prop :=
  f (vector 5 21) ≠ 0 ∧ (f (vector 5 6) ≠ 0 ∨ f (vector 5 10) ≠ 0)

theorem hit {U : Fin r → Form F 5} {V : Fin r → Form F 7} {W : Fin r → ℕ → F}
    (h : Scheme U V W) (cheap : r ≤ 17) : ∃ i, mixed (U i) := by
  have hx := weight_bound U V W h (vector 5 6) (by decide +kernel)
  have hy := weight_bound U V W h (vector 5 10) (by decide +kernel)
  have hxy := weight_bound U V W h (vector 5 6 + vector 5 10) (by decide +kernel)
  have ht := weight_bound U V W h (vector 5 21) (by decide +kernel)
  exact cross U _ _ _ (by omega)

def dir (u : Vec F 5) (x : Vec F 5) : F := ∑ i, u i * x i
def candidates : List ℕ := [3,21,24,4,6,12,9,11,18,23,26,29]

set_option maxHeartbeats 3000000

theorem enumeration : ∀ u : Vec F 5,
    (dir u (vector 5 21) ≠ 0 ∧ (dir u (vector 5 6) ≠ 0 ∨ dir u (vector 5 10) ≠ 0)) ↔
      ∃ c ∈ candidates, u = vector 5 c := by
  decide +kernel

def monomial (a : ℕ) (i : Fin a) : Vec F a := fun j => if i = j then 1 else 0

theorem coordinates (f : Form F a) (x : Vec F a) :
    (∑ i : Fin a, f (monomial a i) * x i) = f x := by
  have id : ∑ i : Fin a, x i • monomial a i = x := by
    funext j
    simp [sum_apply, monomial]
  calc
    _ = f (∑ i : Fin a, x i • monomial a i) := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [id]

theorem slot {U : Fin r → Form F 5} {V : Fin r → Form F 7} {W : Fin r → ℕ → F}
    (h : Scheme U V W) (cheap : r ≤ 17) :
    ∃ i, ∃ c ∈ candidates, ∀ x, U i x = dir (vector 5 c) x := by
  obtain ⟨i,hi⟩ := hit h cheap
  let u := fun j => U i (monomial 5 j)
  have eq (x) : dir u x = U i x := coordinates _ _
  unfold mixed at hi
  simp only [← eq] at hi
  obtain ⟨c,hc,hu⟩ := (enumeration u).mp hi
  exact ⟨i,c,hc,fun x => hu ▸ (eq x).symm⟩

#print axioms forced
#print axioms slot

end MixedSlots
