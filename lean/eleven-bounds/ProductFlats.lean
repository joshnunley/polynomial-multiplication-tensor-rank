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

open Submodule

/-- In one nonzero coset of D, separate a representative from its
differences. T may discard any differences already in the current span U.
The new rank is exactly one plus the rank of the differences modulo U. -/
theorem coset (U D : Submodule K V) (h : U ≤ D) (S : Set V) (x : V)
    (hx : x ∈ S) (out : x ∉ D) (T : Finset V)
    (inside : ∀ y ∈ S, y - x ∈ D)
    (sound : ∀ z ∈ T, ∃ y ∈ S, z = y - x)
    (cover : ∀ y ∈ S, y - x ∈ U ∨ y - x ∈ T) :
    finrank K ↥(U ⊔ span K S) = finrank K ↥(U ⊔ span K (T : Set V)) + 1 ∧
    finrank K ↥(U ⊔ span K S) ≤ finrank K U + 1 + T.card := by
  let W := U ⊔ span K (T : Set V)
  have WD : W ≤ D := by
    refine sup_le h (span_le.mpr ?_)
    rintro z hz
    obtain ⟨y,hy,rfl⟩ := sound z hz
    exact inside y hy
  have eq : U ⊔ span K S = W ⊔ K ∙ x := by
    apply le_antisymm
    · refine sup_le ((show U ≤ W from le_sup_left).trans le_sup_left) (span_le.mpr ?_)
      intro y hy
      have diff : y - x ∈ W := by
        rcases cover y hy with a|b
        · exact mem_sup_left a
        · exact mem_sup_right (subset_span b)
      rw [← sub_add_cancel y x]
      exact add_mem (mem_sup_left diff) (mem_sup_right (mem_span_singleton_self x))
    · refine sup_le (sup_le le_sup_left (span_le.mpr ?_))
        ((span_singleton_le_iff_mem _ _).mpr (mem_sup_right (subset_span hx)))
      intro z hz
      obtain ⟨y,hy,rfl⟩ := sound z hz
      exact mem_sup_right (sub_mem (subset_span hy) (subset_span hx))
  have nz : x ≠ 0 := by rintro rfl; exact out D.zero_mem
  have dis : Disjoint W (K ∙ x) := disjoint_span_singleton.mpr fun a => (out (WD a)).elim
  have dim := finrank_sup_add_finrank_inf_eq W (K ∙ x)
  rw [dis.eq_bot,finrank_bot,Nat.add_zero,finrank_span_singleton nz] at dim
  rw [eq,dim]
  refine ⟨rfl,?_⟩
  have bound : finrank K (span K (T : Set V)) ≤ T.card := finrank_span_finset_le_card T
  have := finrank_sup_add_finrank_inf_eq U (span K (T : Set V))
  unfold W
  omega

#print axioms coset

end ProductFlats
