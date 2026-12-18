import DCost
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

variable (U : Submodule K (V →ₗ[K] W)) (S : Finset (V →ₗ[K] W))

/-- Follow a linear combination, telescoping the rank changes. -/
theorem chain (c : (V →ₗ[K] W) → K)
    (small : ∀ M ∈ S, rk M ≤ 2) (nz : ∀ M ∈ S, c M ≠ 0)
    (A : V →ₗ[K] W) (h : A ∈ U) :
    size (U ⊔ span K (S : Set (V →ₗ[K] W))) + rk A ≤
      size U + 2 * S.card + rk (A + ∑ M ∈ S, c M • M) := by
  classical
  induction S using Finset.induction_on generalizing U A with
  | empty => simp
  | @insert M S hm ih =>
    have ne := nz M (mem_insert_self M S)
    have b : rk (c M • M) ≤ 2 := by
      unfold rk
      rw [LinearMap.range_smul _ _ ne]
      exact small M (mem_insert_self M S)
    have inc := increment U A (c M • M) h
    have step : A + c M • M ∈ U ⊔ K ∙ (c M • M) :=
      add_mem (mem_sup_left h) (mem_sup_right (mem_span_singleton_self _))
    have z := ih _ (fun i hi => small i (mem_insert_of_mem hi))
      (fun i hi => nz i (mem_insert_of_mem hi)) _ step
    rw [Finset.coe_insert,Submodule.span_insert,← sup_assoc,
      ← span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ne) M,card_insert_of_notMem hm,
      sum_insert hm,← add_assoc A]
    omega

variable {E : Type*} [AddCommGroup E] [Module K E]

/-- A minimal set whose span meets U has no redundancy. -/
theorem minimal_span (U : Submodule K E) (T : Finset E)
    (hit : ¬ Disjoint U (span K (T : Set E)))
    (least : ∀ S ⊂ T, Disjoint U (span K (S : Set E))) :
    finrank K (span K (T : Set E)) = T.card := by
  classical
  obtain ⟨b,sub,eq,ind⟩ := exists_linearIndependent K (T : Set E)
  have fin := (Finset.finite_toSet T).subset sub
  have e : fin.toFinset = T := by
    have inc : fin.toFinset ⊆ T := by
      intro x hx
      exact sub (fin.mem_toFinset.mp hx)
    by_contra n
    apply hit
    have d := least _ (Finset.ssubset_iff_subset_ne.mpr ⟨inc,n⟩)
    rwa [fin.coe_toFinset,eq] at d
  let := fin.fintype
  have h := finrank_span_eq_card ind
  rw [Subtype.range_val,eq] at h
  rw [h,← e]
  simp

/-- A smallest collection of outside generators with a nontrivial
combination in U grows the dimension by at least its size minus one. -/
theorem join_bound [FiniteDimensional K E] (U : Submodule K E) (T : Finset E)
    (out : ∀ M ∈ T, M ∉ U)
    (hit : ¬ Disjoint U (span K (T : Set E)))
    (least : ∀ S ⊂ T, Disjoint U (span K (S : Set E))) :
    2 ≤ T.card ∧ finrank K U + T.card ≤ finrank K ↥(U ⊔ span K (T : Set E)) + 1 := by
  classical
  have ne : T.Nonempty := by
    by_contra! e
    simp [e] at hit
  obtain ⟨x,hx⟩ := ne
  have sub := erase_ssubset hx
  have bound := minimal_span U T hit least
  have full : span K (T : Set E) ≤ span K (↑(T.erase x) : Set E) ⊔ K ∙ x := by
    rw [sup_comm,← span_insert,← coe_insert,insert_erase hx]
  have rank := Submodule.finrank_mono full
  have add := Submodule.finrank_sup_add_finrank_inf_eq (span K (↑(T.erase x) : Set E)) (K ∙ x)
  have d := Submodule.finrank_sup_add_finrank_inf_eq U (span K (↑(T.erase x) : Set E))
  rw [Submodule.finrank_eq_zero.mpr (least _ sub).eq_bot] at d
  have h := Submodule.finrank_mono
    (sup_le_sup_left (Submodule.span_mono (show (↑(T.erase x) : Set E) ⊆ (T : Set E) from
      erase_subset _ _)) U)
  have n : x ≠ 0 := by intro e; exact out x hx (by simp [e])
  rw [finrank_span_singleton n] at add
  refine ⟨?_,by omega⟩
  by_contra! lt
  have eq : T.card = 1 := by have := Finset.card_pos.mpr ⟨x,hx⟩; omega
  obtain ⟨a,rfl⟩ := card_eq_one.mp eq
  apply hit
  rw [coe_singleton,disjoint_span_singleton]
  exact fun hm => (out a (by simp) hm).elim

/-- Quantitative extension step. The minimum rank penalty is charged
once for the whole crossing, even if it joins many new directions. -/
theorem grow (small : ∀ M ∈ S, rk M ≤ 2) (out : ∀ M ∈ S, M ∉ U)
    (hit : ¬ Disjoint U (span K (S : Set (V →ₗ[K] W))))
    (least : ∀ T ⊂ S, Disjoint U (span K (T : Set (V →ₗ[K] W)))) :
    2 ≤ S.card ∧ finrank K U + S.card ≤ finrank K ↥(U ⊔ span K (S : Set (V →ₗ[K] W))) + 1 ∧
    ∃ A ∈ U, A ≠ 0 ∧
      size (U ⊔ span K (S : Set (V →ₗ[K] W))) + rk A ≤ size U + 2 * S.card := by
  classical
  obtain ⟨card,dim⟩ := join_bound U S out hit least
  rw [Submodule.disjoint_def] at hit
  push Not at hit
  obtain ⟨A,h,mem,ne⟩ := hit
  obtain ⟨c,_,sum⟩ := Submodule.mem_span_finset.mp (neg_mem mem)
  have nz : ∀ M ∈ S, c M ≠ 0 := by
    intro M hm e
    have rel := Finset.add_sum_erase S (fun N => c N • N) hm
    rw [sum,e,zero_smul,zero_add] at rel
    have m : -A ∈ span K (↑(S.erase M) : Set (V →ₗ[K] W)) := by
      rw [← rel]
      exact Submodule.sum_mem _ fun N hn => Submodule.smul_mem _ _ (subset_span hn)
    exact ne (neg_eq_zero.mp (Submodule.disjoint_def.mp (least _ (erase_ssubset hm)) _
      (neg_mem h) m))
  have g := chain U S c small nz A h
  rw [sum,add_neg_cancel] at g
  have z : rk (0 : V →ₗ[K] W) = 0 :=
    Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr rfl)
  rw [z,Nat.add_zero] at g
  exact ⟨card,dim,A,h,ne,g⟩

#print axioms chain
#print axioms grow

end ShiftSpace
end
