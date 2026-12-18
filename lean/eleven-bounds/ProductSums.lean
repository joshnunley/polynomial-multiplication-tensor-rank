import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! How much rank is visible on a small starting subspace?
S indexes independent product classes. We project each class to its
defect in the target space. Two disjoint pairs of defects with equal
sum give four slots on at most three dimensions. In the other case,
r extra slots lie over at most r defects, together with their representatives. -/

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

/-- Count the triple sums outside S. Each fiber consists of disjoint triples. -/
theorem triple_bound [Fintype G] (S : Finset G) (two : ∀ x : G, x + x = 0)
    (unique : UniquePairs S) :
    S.card.choose 3 ≤ (Fintype.card G - S.card) * (S.card / 3) := by
  let triples := S.powersetCard 3
  have maps : ∀ U ∈ triples, total U ∈ (univ \ S : Finset G) := by
    exact fun U h => mem_sdiff.mpr ⟨mem_univ _, outside two unique h⟩
  have capacity (y : G) :
      (triples.filter fun U => total U = y).card ≤ S.card / 3 := by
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
    rw [card_biUnion dis] at bound
    have eq : ∑ u ∈ T, (id u).card = T.card * 3 := by
      calc
        _ = ∑ _u ∈ T, 3 := sum_congr rfl fun u hu => (mem_powersetCard.mp (lift hu).1).2
        _ = _ := by simp
    rw [eq] at bound
    change T.card ≤ S.card / 3
    omega
  have bound : triples.card ≤ (univ \ S : Finset G).card * (S.card / 3) := by
    rw [card_eq_sum_card_fiberwise (f := total) maps]
    apply le_trans (sum_le_sum fun y _ => capacity y)
    simp
  unfold triples at bound
  rwa [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ] at bound

theorem eleven [Fintype G] (S : Finset G) (size : S.card = 11) (ambient : Fintype.card G = 64)
    (two : ∀ x : G, x + x = 0) : ¬ UniquePairs S := by
  intro unique
  have h := triple_bound S two unique
  rw [size,ambient] at h
  exact (by decide : ¬ (11).choose 3 ≤ (64 - 11) * (11 / 3)) h

variable {ι : Type*}

/-- Two different pairs of elements with equal sum cannot share a member. -/
theorem disjoint_pairs {A B : Finset G} (a : A.card = 2) (b : B.card = 2)
    (ne : A ≠ B) (eq : ∑ x ∈ A, x = ∑ x ∈ B, x) : Disjoint A B := by
  classical
  refine disjoint_left.mpr ?_
  intro x ax bx
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (A.erase x).card = 1 by
    rw [card_erase_of_mem ax,a])
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (B.erase x).card = 1 by
    rw [card_erase_of_mem bx,b])
  rw [← add_sum_erase _ _ ax,← add_sum_erase _ _ bx,hu,hv,sum_singleton,sum_singleton] at eq
  obtain rfl := add_left_cancel eq
  exact ne (by rw [← insert_erase ax,← insert_erase bx,hu,hv])

omit [AddCommGroup G] in
/-- If the image is small, we can pick r extra slots and a disjoint set
of representatives of their values. This statement needs no group law. -/
theorem spare (S : Finset ι) (f : ι → G) (r : ℕ)
    (many : (S.image f).card + r ≤ S.card) :
    ∃ E ⊆ S, E.card = r ∧ ∃ T ⊆ S, Disjoint E T ∧ T.image f = E.image f ∧
      T.card = (E.image f).card := by
  classical
  by_cases empty : S = ∅
  · simp [empty] at many
    exact ⟨∅,empty_subset _,by simp [many],∅,empty_subset _,by simp⟩
  obtain ⟨i,_⟩ := nonempty_iff_ne_empty.mpr empty
  let : Nonempty ι := ⟨i⟩
  choose! g hg eg using (fun y (hy : y ∈ S.image f) => mem_image.mp hy)
  let R := (S.image f).image g
  have rest : r ≤ (S \ R).card := by
    have c : R.card ≤ (S.image f).card := card_image_le
    have := le_card_sdiff R S
    omega
  obtain ⟨E,sub,sz⟩ := exists_subset_card_eq rest
  have es : E ⊆ S := sub.trans sdiff_subset
  have isub : E.image f ⊆ S.image f := image_subset_image es
  refine ⟨E,es,sz,(E.image f).image g,?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun y hy => hg y (isub hy)
  · exact (disjoint_sdiff.symm.mono sub (image_subset_image isub))
  · rw [image_image]
    exact image_congr (g:=id) (fun y hy => eg y (isub hy)) |>.trans image_id
  · refine card_image_of_injOn ?_
    intro a ha b hb eq
    exact (eg a (isub ha)).symm.trans ((congrArg f eq).trans (eg b (isub hb)))

/-- If d distinct defects force a collision, at least r extra slots
are available whenever there is no collision and S has d+r-1 members. -/
theorem starts [Fintype G] (S : Finset ι) (f : ι → G) (d r : ℕ)
    (enough : d + r ≤ S.card + 1) (two : ∀ x : G, x + x = 0)
    (small : (Fintype.card G - d) * (d / 3) < d.choose 3) :
    (∃ A ∈ (S.image f).powersetCard 2, ∃ B ∈ (S.image f).powersetCard 2,
      Disjoint A B ∧ total A = total B) ∨
    (∃ E ⊆ S, E.card = r ∧ ∃ T ⊆ S, Disjoint E T ∧ T.image f = E.image f ∧
      T.card = (E.image f).card) := by
  classical
  by_cases h : (S.image f).card + r ≤ S.card
  · exact Or.inr (spare S f r h)
  obtain ⟨D,sub,size⟩ := exists_subset_card_eq
    (show d ≤ (S.image f).card by omega)
  have no : ¬ UniquePairs D := by
    intro u
    have b := triple_bound D two u
    rw [size] at b
    exact small.not_ge b
  unfold UniquePairs at no
  push Not at no
  obtain ⟨A,ha,B,hb,eq,ne⟩ := no
  obtain ⟨xa,a⟩ := mem_powersetCard.mp ha
  obtain ⟨xb,b⟩ := mem_powersetCard.mp hb
  exact Or.inl ⟨A,mem_powersetCard.mpr ⟨xa.trans sub,a⟩,B,
    mem_powersetCard.mpr ⟨xb.trans sub,b⟩,disjoint_pairs a b ne eq,eq⟩

theorem sizes : (32 - 9) * (9 / 3) < (9).choose 3 ∧
    (32 - 10) * (10 / 3) < (10).choose 3 ∧
    (64 - 11) * (11 / 3) < (11).choose 3 := by decide

#print axioms eleven
#print axioms triple_bound
#print axioms starts
#print axioms sizes

end ProductSums
