import DLink
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

variable (S : Finset (V →ₗ[K] W))

/-- A family cannot be separated into a nonzero matrix subspace and
a complementary family consisting of the generators outside it. -/
def Joined : Prop :=
  ∀ U : Submodule K (V →ₗ[K] W), U ≤ span K (S : Set (V →ₗ[K] W)) → U ≠ ⊥ →
    Disjoint U (span K (↑(S.filter (· ∉ U)) : Set (V →ₗ[K] W))) →
    span K (S : Set (V →ₗ[K] W)) ≤ U

/-- When the minimum nonzero rank is one the budget is 3d-1.
Otherwise every extension costs at most two per new dimension. -/
def Budget (p d z : ℕ) : Prop :=
  (p = 1 → z + 1 ≤ 3*d) ∧ (p = 2 → z ≤ 2*d + 2)

theorem component (small : ∀ M ∈ S, rk M ≤ 2) (joined : Joined S)
    {A : V →ₗ[K] W} (mem : A ∈ span K (S : Set (V →ₗ[K] W))) (ne : A ≠ 0)
    (min : ∀ M ∈ span K (S : Set (V →ₗ[K] W)), M ≠ 0 → rk A ≤ rk M) :
    Budget (rk A) (finrank K (span K (S : Set (V →ₗ[K] W))))
      (size (span K (S : Set (V →ₗ[K] W)))) := by
  classical
  let L := span K (S : Set (V →ₗ[K] W))
  let Good (d : ℕ) := ∃ U : Submodule K (V →ₗ[K] W),
    U ≤ L ∧ A ∈ U ∧ finrank K U = d ∧ Budget (rk A) d (size U)
  have init : Good 1 := by
    refine ⟨K ∙ A,(span_singleton_le_iff_mem _ _).mpr mem,
      mem_span_singleton_self _,finrank_span_singleton ne,?_⟩
    rw [singleton]
    unfold Budget
    omega
  have lo : 1 ≤ finrank K L := by
    obtain ⟨U,h,_,d,_⟩ := init
    exact d ▸ Submodule.finrank_mono h
  obtain ⟨U,inside,ha,dim,budget⟩ := Nat.findGreatest_spec lo init
  suffices h : L ≤ U by
    have eq := le_antisymm inside h
    rw [← dim,eq] at budget
    exact budget
  refine joined U inside (fun h => ne (by simpa [h] using ha)) ?_
  let R := S.filter (· ∉ U)
  let bad (T : Finset (V →ₗ[K] W)) := ¬ Disjoint U (span K (T : Set (V →ₗ[K] W)))
  by_contra hit
  obtain ⟨T,hT,best⟩ := Finset.exists_min_image (R.powerset.filter bad) Finset.card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),hit⟩⟩
  obtain ⟨sub,h⟩ := mem_filter.mp hT
  have subR := mem_powerset.mp sub
  have subS : T ⊆ S := subR.trans (filter_subset _ _)
  have least : ∀ B ⊂ T, ¬ bad B := fun B bt b =>
    (not_le.mpr (Finset.card_lt_card bt)) (best B
      (mem_filter.mpr ⟨mem_powerset.mpr (bt.1.trans subR),b⟩))
  obtain ⟨card,gain,B,hb,bne,cost⟩ := grow U T
    (fun M hm => small M (subS hm)) (fun M hm => (mem_filter.mp (subR hm)).2) h
    (fun B bt => not_not.mp (least B bt))
  let N := U ⊔ span K (T : Set (V →ₗ[K] W))
  have le : N ≤ L := sup_le inside (Submodule.span_mono subS)
  have lower : rk A ≤ rk B := min _ (inside hb) bne
  have more : Budget (rk A) (finrank K N) (size N) := by
    unfold N Budget
    unfold Budget at budget
    omega
  have ok : Good (finrank K N) := ⟨N,le,mem_sup_left ha,rfl,more⟩
  have upper := Nat.le_findGreatest (Submodule.finrank_mono le) ok
  change finrank K U + T.card ≤ finrank K N + 1 at gain
  omega

#print axioms component

theorem joined_bound (small : ∀ M ∈ S, rk M ≤ 2) (joined : Joined S)
    (ne : span K (S : Set (V →ₗ[K] W)) ≠ ⊥) :
    let L := span K (S : Set (V →ₗ[K] W))
    size L + 1 ≤ 3 * finrank K L ∨ size L ≤ 2 * finrank K L + 2 := by
  classical
  let L := span K (S : Set (V →ₗ[K] W))
  have zero (A : V →ₗ[K] W) : rk A = 0 ↔ A = 0 :=
    Submodule.finrank_eq_zero.trans LinearMap.range_eq_bot
  by_cases one : ∃ A ∈ L, rk A = 1
  · obtain ⟨A,ha,h⟩ := one
    have nz : A ≠ 0 := fun p => by have := (zero A).mpr p; omega
    exact Or.inl ((component S small joined ha nz (fun M _ n => by
      have := mt (zero M).mp n; omega)).1 h)
  obtain ⟨M,hm,n⟩ : ∃ M ∈ S, M ≠ 0 := by
    by_contra! h
    exact ne (bot_unique (Submodule.span_le.mpr fun x hx => h x hx))
  have inL : M ∈ L := subset_span hm
  have p (B : V →ₗ[K] W) (hb : B ∈ L) (b : B ≠ 0) : 2 ≤ rk B := by
    have ne1 : rk B ≠ 1 := fun h => one ⟨B,hb,h⟩
    have := mt (zero B).mp b
    omega
  have eq := le_antisymm (small M hm) (p M inL n)
  exact Or.inr ((component S small joined inL n
    (fun B hb b => eq.le.trans (p B hb b))).2 eq)

#print axioms joined_bound

end ShiftSpace
end
