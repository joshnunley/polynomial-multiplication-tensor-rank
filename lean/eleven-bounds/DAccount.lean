import DSupport

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

variable {ι E : Type*} [AddCommGroup E] [Module K E]
variable {u v : ι → ℕ → K} {w : ι → E} {S : Finset ι} {b : ℕ → E}
open scoped Classical

theorem split_slots [DecidableEq ι] (notJoined : ¬ Joined (mats m n u v S)) :
    ∃ T ⊂ S, ∃ R ⊂ S, Disjoint T R ∧ T ∪ R = S ∧
      Disjoint (space m n u v T) (space m n u v R) := by
  unfold Joined at notJoined
  push Not at notJoined
  obtain ⟨U,sub,ne,dis,bad⟩ := notJoined
  let p (i : ι) := diff m n (u i) (v i) ∈ U
  let T := S.filter p
  let R := S.filter fun i => ¬ p i
  have inside : space m n u v T ≤ U := space_le fun i hi => (mem_filter.mp hi).2
  have away : Disjoint U (space m n u v R) := by
    apply dis.mono_right
    apply space_le
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    apply Submodule.subset_span
    exact mem_filter.mpr ⟨mem_image_of_mem _ a,b⟩
  refine ⟨T,?_,R,?_,?_,?_,away.mono_left inside⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun e => bad ?_⟩
    rw [e] at inside
    exact inside
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun e => ne ?_⟩
    rw [e] at away
    exact bot_unique fun x hx => Submodule.disjoint_def.mp away x hx (sub hx)
  · exact Finset.disjoint_left.mpr fun i hi hr => (mem_filter.mp hr).2 (mem_filter.mp hi).2
  · exact filter_union_filter_not_eq p S

theorem rank_sum (s d : ℕ) (b c : ℕ → E) :
    rk (window K s (residue d (b+c)) 0) ≤
      rk (window K s (residue d b) 0) + rk (window K s (residue d c) 0) := by
  have e : window K s (residue d (b+c)) 0 =
      window K s (residue d b) 0 + window K s (residue d c) 0 := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.add_apply,window_apply,window_apply,window_apply,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [residue,Pi.add_apply,← smul_add]
    congr 1
    abel
  rw [e]
  exact add_bound _ _

#print axioms split_slots
#print axioms rank_sum

variable [Fintype K]

/-- Pass to a component carrying more than twice its dimension in
independent output coordinates. The inequalities are monotone in width. -/
theorem Table.account (h : Table m n u v w S b)
    (hm : Fintype.card K ≤ m) (hn : Fintype.card K ≤ n)
    (rich : 2 * width m n u v S < outputRank K (m+n) b) :
    max m n ≤ 2 * width m n u v S ∧ m+n < 3 * width m n u v S := by
  classical
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases ok : Joined (mats m n u v S)
    · exact h.large hm hn rich ok
    obtain ⟨T,sub,R,sub',dis,eq,ind⟩ := split_slots ok
    have e : width m n u v S = width m n u v T + width m n u v R := by
      rw [← eq]
      unfold width
      rw [space_union]
      have sum : ∀ A B : Submodule K (MatrixSpace K m n), Disjoint A B →
          finrank K ↥(A ⊔ B) = finrank K A + finrank K B := by
        intro A B d
        have z := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=MatrixSpace K m n) A B
        rwa [d.eq_bot,finrank_bot,Nat.add_zero] at z
      exact sum _ _ ind
    obtain ⟨b₁,b₂,h₁,h₂,rfl⟩ := separate_tables dis ind (show Table m n u v w (T ∪ R) b by
      rw [eq]; exact h)
    have bound : outputRank K (m+n) (b₁+b₂) ≤ outputRank K (m+n) b₁ + outputRank K (m+n) b₂ :=
      rank_sum _ _ b₁ b₂
    by_cases first : 2 * width m n u v T < outputRank K (m+n) b₁
    · have g := ih T sub h₁ first
      omega
    · have g := ih R sub' h₂ (by omega)
      omega

#print axioms Table.account

end ShiftSpace
end
