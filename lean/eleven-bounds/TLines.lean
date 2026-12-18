import TPoly
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


abbrev Four := Fin 4
abbrev Line := Four → A

structure Arrangement (D : Circuit) where
  x : Line
  nz : ∀ i, x i ≠ 0
  spare : Finset I
  count : spare.card = 2
  blank : ∀ j ∈ spare, ∀ i, D.u j (x i) = 0
  owner : I → Four
  zero : ∀ j, D.u j (x (owner j)) = 0

variable {D : Circuit} (G : Arrangement D)

def Arrangement.rest := (univ : Finset I) \ G.spare
def Arrangement.group (i : Four) := G.rest.filter (fun j => G.owner j = i)
def Arrangement.live (i : Four) := G.rest \ G.group i

theorem Arrangement.rest_size : G.rest.card = 12 := by
  rw [rest,card_sdiff_of_subset (subset_univ _),G.count]; rfl

theorem Arrangement.group_le (i : Four) : G.group i ⊆ G.rest := filter_subset _ _

theorem Arrangement.mem_group {i : Four} {j : I} :
    j ∈ G.group i ↔ j ∉ G.spare ∧ G.owner j = i := by
  simp [group,rest]

theorem Arrangement.mem_live {i : Four} {j : I} :
    j ∈ G.live i ↔ j ∉ G.spare ∧ G.owner j ≠ i := by
  simp [live,group,rest]
  exact fun h => Or.inl h

theorem Arrangement.inj (i : Four) : Function.Injective (product (G.x i)) := by
  intro y z h
  exact ShortProducts.injective (G.nz i) fun k hk => congrFun h ⟨k,hk⟩

theorem Arrangement.active_sub (i : Four) : TightImages.active D.u (G.x i) ⊆ G.live i := by
  intro j hj
  have hn : D.u j (G.x i) ≠ 0 := by simpa [TightImages.active] using hj
  exact G.mem_live.mpr ⟨fun h => hn (G.blank j h i),fun e => hn (by rw [← e]; exact G.zero j)⟩

theorem Arrangement.group_bound (i : Four) : (G.group i).card ≤ 3 := by
  have lo := TightImages.demand D.law (G.inj i)
  have le := card_le_card (G.active_sub i)
  rw [TightImages.active_card, live,card_sdiff_of_subset (G.group_le i),G.rest_size] at le
  omega

theorem Arrangement.group_size (i : Four) : (G.group i).card = 3 := by
  have tot : ∑ a, (G.group a).card = G.rest.card := by
    simpa [group] using sum_fiberwise G.rest G.owner (fun _ => (1 : ℕ))
  apply le_antisymm (G.group_bound i)
  by_contra! ht
  have small : ∑ a, (G.group a).card < ∑ _a : Four, (3 : ℕ) :=
    sum_lt_sum (fun a _ => G.group_bound a) ⟨i,mem_univ _,ht⟩
  rw [tot,G.rest_size] at small
  simp [Four] at small

theorem Arrangement.live_size (i : Four) : (G.live i).card = 9 := by
  rw [live,card_sdiff_of_subset (G.group_le i),G.rest_size,G.group_size]

theorem Arrangement.full (i : Four) : TightImages.active D.u (G.x i) = G.live i := by
  apply eq_of_subset_of_card_le (G.active_sub i)
  rw [G.live_size,TightImages.active_card]
  exact TightImages.demand D.law (G.inj i)

theorem Arrangement.active_iff (i : Four) (j : I) :
    D.u j (G.x i) ≠ 0 ↔ j ∉ G.spare ∧ G.owner j ≠ i := by
  rw [← G.mem_live,← G.full]
  simp [TightImages.active]

end Pencil
end

#print axioms Pencil.Arrangement.group_size
#print axioms Pencil.Arrangement.full
#print axioms Pencil.Arrangement.active_iff
