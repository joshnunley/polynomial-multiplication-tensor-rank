import ElevenProducts
import ShortProducts
import Mathlib.Algebra.BigOperators.Fin

/-! Exact ranks under the unrestricted bilinear cost model for the five
    elementary cases. Build ElevenProducts and ShortProducts first. -/

namespace ExactShortProducts

open ElevenProducts ShortProducts

variable {p a b r : ℕ} [Fact p.Prime]

def costs (p : ℕ) [Fact p.Prime] (a b : ℕ) : Set ℕ :=
  { r | ∃ (U : Fin r → Form (ZMod p) a) (V : Fin r → Form (ZMod p) b)
      (w : Fin r → ℕ → ZMod p), Scheme U V w }

noncomputable def form (p : ℕ) [Fact p.Prime] (a n : ℕ) : Form (ZMod p) a where
  toFun x := ∑ i : Fin a, (digit p n i : ZMod p) * x i
  map_add' := by
    intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem sum_terms (xs : Formula) (f : Term → ZMod p) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => f ((x :: xs).get i))).symm

theorem attainable {xs : Formula} (dims : a+b-1 = 11) (h : Realizes p a b r xs) :
    r ∈ costs p a b := by
  obtain ⟨len, eval⟩ := h
  subst r
  refine ⟨fun i => form p a (xs.get i).1, fun i => form p b (xs.get i).2.1,
    fun i k => (digit p (xs.get i).2.2 k : ZMod p), ?_⟩
  intro x y k bound
  have eq := eval x y ⟨k, by omega⟩
  unfold run at eq
  rw [sum_terms] at eq
  exact eq.symm

theorem binary_one : IsLeast (costs 2 1 11) 11 := by
  refine ⟨attainable rfl upper2_1, ?_⟩
  rintro r ⟨U,V,w,h⟩
  exact width_one U V w h

theorem ternary_one : IsLeast (costs 3 1 11) 11 := by
  refine ⟨attainable rfl upper3_1, ?_⟩
  rintro r ⟨U,V,w,h⟩
  exact width_one U V w h

theorem binary_two : IsLeast (costs 2 2 10) 15 := by
  refine ⟨attainable rfl upper2_2, ?_⟩
  rintro r ⟨U,V,w,h⟩
  exact two_binary U V w h

theorem ternary_two : IsLeast (costs 3 2 10) 14 := by
  refine ⟨attainable rfl upper3_2, ?_⟩
  rintro r ⟨U,V,w,h⟩
  exact two_ternary U V w h

theorem binary_three : IsLeast (costs 2 3 9) 17 := by
  refine ⟨attainable rfl upper2_3, ?_⟩
  rintro r ⟨U,V,w,h⟩
  exact three_binary U V w h

#print axioms binary_one
#print axioms ternary_one
#print axioms binary_two
#print axioms ternary_two
#print axioms binary_three

end ExactShortProducts
