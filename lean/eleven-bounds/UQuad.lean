import DNeed
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.RingDivision

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

def quad (p : K × K) : K[X] := X^2 + (C p.1 * X + C p.2)

theorem quad_spec (p : K × K) : (quad p).Monic ∧ (quad p).natDegree = 2 := by
  have low : (C p.1 * X + C p.2).natDegree < 2 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have a := natDegree_C_mul_le p.1 (X : K[X])
    rw [natDegree_X] at a
    rw [natDegree_C]
    omega
  constructor
  · exact monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast low))
  · rw [quad,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact low),
      natDegree_X_pow]

theorem quad_inj : Function.Injective (quad (K:=K)) := by
  intro a b eq
  apply Prod.ext
  · simpa [quad,coeff_C_mul,coeff_X_pow,coeff_C] using congrArg (fun p => coeff p 1) eq
  · simpa [quad,coeff_C_mul,coeff_X_pow,coeff_C] using congrArg (fun p => coeff p 0) eq

def pair (K : Type*) [Field K] : Sym2 K → K × K :=
  Sym2.lift ⟨fun x y => (-(x+y),x*y),fun x y => by dsimp; rw [add_comm,mul_comm]⟩

/-- A monic quadratic with a root comes from an unordered pair of roots,
including the possibility of a double root in characteristic two. -/
theorem irreducible_quad {p : K × K} (out : p ∉ Set.range (pair K)) :
    Irreducible (quad p) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(quad_spec p).2,Finset.mem_Icc]; decide
  · intro x hx
    apply out
    simp only [Polynomial.IsRoot,quad,eval_add,eval_pow,eval_X,eval_C,eval_mul] at hx
    refine ⟨s(x,-p.1-x),?_⟩
    change (-(x + (-p.1-x)), x * (-p.1-x)) = p
    apply Prod.ext
    · dsimp; ring
    · dsimp
      rw [← sub_eq_zero]
      calc
        _ = -(x^2 + (p.1*x + p.2)) := by ring
        _ = 0 := by rw [hx,neg_zero]

variable [Fintype K]
theorem pick (c : ℕ) (cap : 2*c + Fintype.card K ≤ (Fintype.card K)^2) :
    ∃ Q : Fin c → K[X], Function.Injective Q ∧
      ∀ i, (Q i).Monic ∧ (Q i).natDegree = 2 ∧ Irreducible (Q i) := by
  let A := { p : K × K // p ∉ Set.range (pair K) }
  have plenty : Fintype.card (Fin c) ≤ Fintype.card A := by
    have bound := Fintype.card_range_le (pair K)
    rw [Sym2.card,Nat.choose_two_right,Nat.add_sub_cancel,Nat.add_mul,one_mul] at bound
    unfold A
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun p => p ∈ Set.range (pair K)),
      Fintype.card_prod]
    rw [Fintype.card_congr (show {x // x ∈ Set.range (pair K)} ≃ ↥(Set.range (pair K)) from Equiv.refl _)]
    rw [sq] at cap
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le plenty
  refine ⟨fun i => quad (e i).val,fun i j t => e.injective (Subtype.ext (quad_inj t)),?_⟩
  exact fun i => ⟨(quad_spec _).1,(quad_spec _).2,irreducible_quad (e i).property⟩

#print axioms pick

end ShiftSpace
end
