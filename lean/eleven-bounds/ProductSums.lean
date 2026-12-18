import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! The starting-point lemma for the second search in checks/audit_poly57.cpp. -/

namespace ProductSums

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def total (U : Finset G) := ∑ u ∈ U, u

def UniquePairs (S : Finset G) : Prop :=
  ∀ A ∈ S.powersetCard 2, ∀ B ∈ S.powersetCard 2, total A = total B → A = B

omit [AddCommGroup G] in
theorem erase_pair {U S : Finset G} {x : G} (h : U ∈ S.powersetCard 3) (hx : x ∈ U) :
    U.erase x ∈ S.powersetCard 2 := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨Subset.trans (erase_subset _ _) sub, by
    rw [card_erase_of_mem hx, card]⟩

theorem outside {S U : Finset G} (two : ∀ x : G, x + x = 0)
    (unique : UniquePairs S) (h : U ∈ S.powersetCard 3) : total U ∉ S := by
  intro hin
  obtain ⟨sub, card⟩ := mem_powersetCard.mp h
  have hex : (U.erase (total U)).Nonempty := by
    rw [← card_pos]
    by_cases hu : total U ∈ U
    · rw [card_erase_of_mem hu, card]
      decide
    · rw [erase_eq_of_notMem hu, card]
      decide
  obtain ⟨x, hx⟩ := hex
  obtain ⟨ne, xu⟩ := mem_erase.mp hx
  have hp : ({x,total U} : Finset G) ∈ S.powersetCard 2 := by
    rw [mem_powersetCard]
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨⟨sub xu, hin⟩, by simp [ne]⟩
  have eq : total (U.erase x) = total {x,total U} := by
    calc
      _ = x + (x + total (U.erase x)) := by rw [← add_assoc, two, zero_add]
      _ = x + total U := by rw [show x + total (U.erase x) = total U from add_sum_erase _ (fun z => z) xu]
      _ = total {x,total U} := by
        change x + total U = ∑ u ∈ ({x,total U} : Finset G), u
        rw [sum_insert (by simp [ne]), sum_singleton]
  have same := unique _ (erase_pair h xu) _ hp eq
  exact (notMem_erase x U) (same.symm ▸ (show x ∈ ({x,total U} : Finset G) by simp))

theorem separate {S U V : Finset G} (unique : UniquePairs S)
    (hu : U ∈ S.powersetCard 3) (hv : V ∈ S.powersetCard 3)
    (ne : U ≠ V) (eq : total U = total V) : Disjoint U V := by
  apply disjoint_left.mpr
  intro x xu xv
  have he : total (U.erase x) = total (V.erase x) := by
    apply add_left_cancel (a := x)
    rw [show x + total (U.erase x) = total U from add_sum_erase _ (fun z => z) xu,
        show x + total (V.erase x) = total V from add_sum_erase _ (fun z => z) xv, eq]
  have same := congrArg (insert x) (unique _ (erase_pair hu xu) _ (erase_pair hv xv) he)
  rw [insert_erase xu, insert_erase xv] at same
  exact ne same

theorem eleven [Fintype G] (S : Finset G) (size : S.card = 11) (ambient : Fintype.card G = 64)
    (two : ∀ x : G, x + x = 0) : ¬ UniquePairs S := by
  intro unique
  let triples := S.powersetCard 3
  have maps : ∀ U ∈ triples, total U ∈ (univ \ S : Finset G) := by
    exact fun U h => mem_sdiff.mpr ⟨mem_univ _, outside two unique h⟩
  have capacity (y : G) :
      (triples.filter fun U => total U = y).card ≤ 3 := by
    let T := triples.filter fun U => total U = y
    have lift {u} (hu : u ∈ T) := mem_filter.mp hu
    have dis : (T : Set (Finset G)).PairwiseDisjoint id := by
      intro u hu v hv ne
      exact separate unique (lift hu).1 (lift hv).1 ne ((lift hu).2.trans (lift hv).2.symm)
    have sub : T.biUnion id ⊆ S := by
      intro x hx
      obtain ⟨u, hu, xu⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (lift hu).1).1 xu
    have bound := card_le_card sub
    rw [card_biUnion dis, size] at bound
    have eq : ∑ u ∈ T, (id u).card = T.card * 3 := by
      calc
        _ = ∑ _u ∈ T, 3 := sum_congr rfl fun u hu => (mem_powersetCard.mp (lift hu).1).2
        _ = _ := by simp
    rw [eq] at bound
    change T.card ≤ 3
    omega
  have bound : triples.card ≤ (univ \ S : Finset G).card * 3 := by
    rw [card_eq_sum_card_fiberwise (f := total) maps]
    apply le_trans (sum_le_sum fun y _ => capacity y)
    simp
  have actual : triples.card = 165 := by
    unfold triples
    rw [card_powersetCard, size]
    decide
  rw [actual, card_sdiff_of_subset (subset_univ _), card_univ, ambient, size] at bound
  omega

#print axioms eleven

end ProductSums
