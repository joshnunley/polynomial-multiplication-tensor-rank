import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Linear algebra behind the extension tests for matrix space completion. -/

open Module
namespace ProductFlats

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- B contains H exactly when B has the full dimension of B + H.
The latter dimension is dim H plus the dimension projected modulo H. -/
theorem completion (H B : Submodule K V) :
    H ≤ B ↔ finrank K B = finrank K ↥(B ⊔ H) := by
  constructor
  · intro h
    rw [sup_eq_left.mpr h]
  · intro h
    have he : B = B ⊔ H := Submodule.eq_of_le_of_finrank_eq le_sup_left h
    exact he.symm ▸ (show H ≤ B ⊔ H from le_sup_right)

/-- Enumerate extensions of U by subspaces E i. Total gain is
subadditive even if their new vectors have additional dependencies. -/
theorem gain_sum (U : Submodule K V) (E : ι → Submodule K V) (s : Finset ι) :
    finrank K ↥(U ⊔ s.sup E) - finrank K U ≤
      ∑ i ∈ s, (finrank K ↥(U ⊔ E i) - finrank K U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq]
    simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ E i) (U ⊔ s.sup E)
    have le : U ≤ (U ⊔ E i) ⊓ (U ⊔ s.sup E) := le_inf le_sup_left le_sup_left
    have mono := Submodule.finrank_mono le
    rw [show (U ⊔ E i) ⊔ (U ⊔ s.sup E) = U ⊔ (E i ⊔ s.sup E) by
      rw [sup_assoc, sup_left_comm (E i) U, ← sup_assoc, sup_idem]] at h
    omega

/-- The threshold is an integer. A full cover must have at least one
extension that adds more than t independent dimensions. -/
theorem dense_extension (U L : Submodule K V) (E : ι → Submodule K V) (s : Finset ι)
    (cover : L ≤ U ⊔ s.sup E) (t : ℕ)
    (need : finrank K U + s.card * t < finrank K L) :
    ∃ i ∈ s, finrank K U + t < finrank K ↥(U ⊔ E i) := by
  by_contra! h
  have mono := Submodule.finrank_mono cover
  have bound : finrank K ↥(U ⊔ s.sup E) - finrank K U ≤ s.card * t := by
    apply (gain_sum U E s).trans
    calc
      _ ≤ ∑ _i ∈ s, t := Finset.sum_le_sum fun i hi => by
        have := h i hi
        omega
      _ = _ := by simp
  omega

#print axioms completion
#print axioms dense_extension

end ProductFlats
