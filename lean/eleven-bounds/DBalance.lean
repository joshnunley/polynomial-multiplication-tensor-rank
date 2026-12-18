import DResponse

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

variable {ι E : Type*} [AddCommGroup E] [Module K E]
variable {u v : ι → ℕ → K} {w : ι → E} {S : Finset ι} {b : ℕ → E}

theorem basisFun (i : Fin n) : Pi.basisFun K (Fin n) i = unitVec K n i.val := by
  funext j
  simp [Pi.basisFun_apply,Pi.single_apply,unitVec,← Fin.ext_iff,eq_comm]

def relations (m n : ℕ) (u v : ι → ℕ → K) (w : ι → E) (S : Finset ι) :=
  ∀ l : Dual K E, ∑ t ∈ S, l (w t) • diff m n (u t) (v t) = 0

theorem Table.balanced (h : Table m n u v w S b) : relations m n u v w S := by
  intro l
  apply (Pi.basisFun K (Fin n)).ext
  intro j
  apply (Pi.basisFun K (Fin m)).ext
  intro i
  have e := (h (i.val+1) i.isLt j.val j.isLt.le).symm.trans
    (Eq.trans (congrArg b (show i.val+1+j.val=i.val+(j.val+1) by omega))
      (h i.val i.isLt.le (j.val+1) j.isLt))
  have z := congrArg l e
  simp only [map_sum,map_smul,smul_eq_mul] at z
  simp only [basisFun,LinearMap.sum_apply,LinearMap.smul_apply,diff_unit _ _ _ _ i.isLt j.isLt,
    smul_eq_mul,LinearMap.zero_apply]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,sub_eq_zero]
  simpa only [mul_comm (l _)] using z

theorem relations.table (h : relations m n u v w S) : ∃ b, Table m n u v w S b := by
  let f (i j : ℕ) := ∑ t ∈ S, (u t i * v t j) • w t
  have step (i j : ℕ) (hi : i < m) (hj : j < n) : f (i+1) j = f i (j+1) := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro l
    have e := congrArg (fun M : MatrixSpace K m n => M (unitVec K n j) (unitVec K m i)) (h l)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,diff_unit _ _ _ _ hi hj,
      LinearMap.zero_apply,smul_eq_mul,mul_sub,sum_sub_distrib] at e
    simpa only [f,map_sub,map_sum,map_smul,smul_eq_mul,mul_comm (l _)] using e
  refine ⟨fun k => f (min k m) (k-min k m),?_⟩
  intro i hi j hj
  change f (min (i+j) m) (i+j-min (i+j) m) = f i j
  induction j generalizing i with
  | zero => simp [min_eq_left hi]
  | succ j ih =>
    by_cases he : i = m
    · rw [min_eq_right (by omega),show i+j.succ-m=j.succ by omega,he]
    · rw [show i + (j+1) = i+1+j by omega,ih _ (by omega) (by omega),
        step _ _ (by omega) (by omega)]

#print axioms Table.balanced
#print axioms relations.table

/-- Slot images and the span of their shift differences. -/
def mats (m n : ℕ) (u v : ι → ℕ → K) (S : Finset ι) : Finset (MatrixSpace K m n) :=
  S.image fun t => diff m n (u t) (v t)

def space (m n : ℕ) (u v : ι → ℕ → K) (S : Finset ι) : Submodule K (MatrixSpace K m n) :=
  span K (mats m n u v S : Set (MatrixSpace K m n))

theorem diff_in {i : ι} (a : i ∈ S) : diff m n (u i) (v i) ∈ space m n u v S :=
  subset_span (mem_image_of_mem (fun t => diff m n (u t) (v t)) a)

theorem space_le {U : Submodule K (MatrixSpace K m n)}
    (h : ∀ i ∈ S, diff m n (u i) (v i) ∈ U) : space m n u v S ≤ U := by
  apply Submodule.span_le.mpr
  intro M hm
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
  exact h i hi

theorem space_union {T : Finset ι} [DecidableEq ι] :
    space m n u v (S ∪ T) = space m n u v S ⊔ space m n u v T := by
  simp only [space,mats,Finset.image_union,Finset.coe_union,Submodule.span_union]

theorem separate {T : Finset ι} [DecidableEq ι] (dis : Disjoint S T)
    (ind : Disjoint (space m n u v S) (space m n u v T))
    (h : relations m n u v w (S ∪ T)) : relations m n u v w S := by
  intro l
  have e := h l
  rw [Finset.sum_union dis] at e
  apply Submodule.disjoint_def.mp ind
  · exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (diff_in hi)
  · have t : (∑ i ∈ T, l (w i) • diff m n (u i) (v i)) ∈ space m n u v T :=
      Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (diff_in hi)
    have aux : ∀ a b : MatrixSpace K m n, a+b = 0 → b ∈ space m n u v T →
        a ∈ space m n u v T := by
      intro a b eq g
      have eq' : a = (-1:K) • b := by
        apply LinearMap.ext
        intro y
        apply LinearMap.ext
        intro x
        have t' := congrArg (fun M : MatrixSpace K m n => M y x) eq
        simp only [LinearMap.add_apply,LinearMap.zero_apply] at t'
        simp [eq_neg_of_add_eq_zero_left t']
      rw [eq']
      exact (space m n u v T).smul_mem _ g
    exact aux _ _ e t

theorem separate_tables {T : Finset ι} [DecidableEq ι] (dis : Disjoint S T)
    (ind : Disjoint (space m n u v S) (space m n u v T))
    (h : Table m n u v w (S ∪ T) b) :
    ∃ b₁ b₂, Table m n u v w S b₁ ∧ Table m n u v w T b₂ ∧ b = b₁ + b₂ := by
  obtain ⟨b₁,h₁⟩ := (separate dis ind h.balanced).table
  refine ⟨b₁,b-b₁,h₁,?_,(add_sub_cancel _ _).symm⟩
  intro i hi j hj
  rw [Pi.sub_apply,h i hi j hj,h₁ i hi j hj,Finset.sum_union dis,add_sub_cancel_left]

#print axioms separate_tables

end ShiftSpace
end
