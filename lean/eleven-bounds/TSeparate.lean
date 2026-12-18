import TTest
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {D : Circuit} {G : Arrangement D} {i : Four}

def Test.error {s r : A} (p : Test s r) (G : Arrangement D) (y : B) : Two :=
  ∑ j ∈ G.spare, D.v j y • p.diff D j

theorem Test.error_eq (p : Test (G.x i) (G.x 2)) (y : B) :
    (∑ j ∈ G.group i, D.v j y • p.diff D j) + p.error G y = 0 := by
  have e := p.relation D y
  rw [← sum_sdiff (subset_univ G.spare)] at e
  have eq : (∑ j ∈ G.group i, D.v j y • p.diff D j) =
      ∑ j ∈ G.rest, D.v j y • p.diff D j := by
    apply sum_subset (G.group_le i)
    intro j hj he
    have hs : j ∉ G.spare := (mem_sdiff.mp hj).2
    have hu : G.owner j ≠ i := fun f => he (G.mem_group.mpr ⟨hs,f⟩)
    rw [p.support hs hu,smul_zero]
  rw [eq]
  exact e

theorem Test.error_zero (p : Test (G.x i) (G.x 2)) {y : B}
    (h : Arrangement.zeroOn (D:=D) (G.group i) y) : p.error G y = 0 := by
  have e := p.error_eq y
  rw [sum_eq_zero (fun j hj => by rw [h j hj,zero_smul]),zero_add] at e
  exact e

theorem Test.apart {k : Four} (p : Test (G.x i) (G.x 2)) (q : Test (G.x k) (G.x 2))
    (hi : i ≠ 2) (hk : k ≠ 2) (hne : i ≠ k) :
    ∃ y, p.error G y ≠ 0 ∧ q.error G y = 0 := by
  obtain ⟨j,hj,hit⟩ := p.hit hi
  obtain ⟨y,e⟩ := G.interpolate 2 (fun l => if l=j then 1 else 0)
  refine ⟨y,?_,q.error_zero ?_⟩
  · intro no
    have z := p.error_eq y
    rw [no,add_zero,sum_eq_single_of_mem j hj] at z
    · obtain ⟨h0,ho⟩ := G.mem_group.mp hj
      rw [e j h0 (by rw [ho]; exact hi),if_pos rfl,one_smul] at z
      exact hit z
    · intro l hl ne
      obtain ⟨hs,ho⟩ := G.mem_group.mp hl
      rw [e l hs (by rw [ho]; exact hi),if_neg ne,zero_smul]
  · intro l hl
    obtain ⟨hs,ho⟩ := G.mem_group.mp hl
    have ne : l ≠ j := by
      intro he
      subst l
      exact hne ((G.mem_group.mp hj).2.symm.trans ho)
    rw [e l hs (by rw [ho]; exact hk),if_neg ne]

theorem incompatible {a b : F} (ha : a ≠ 0) {x y u v : Two} (e : a • x + b • y = 0)
    (g : a • u + b • v = 0)
    (h : ∃ r s : F, r • x + s • y ≠ 0 ∧ r • u + s • v = 0)
    (k : ∃ r s : F, r • u + s • v ≠ 0) : False := by
  have step (z w : Two) (eq : a • z + b • w = 0) : z = (-(a⁻¹*b)) • w := by
    have d := eq_neg_of_add_eq_zero_left eq
    rw [neg_smul,mul_smul,← smul_neg,← d,inv_smul_smul₀ ha]
  rw [step x y e,step u v g] at h
  rw [step u v g] at k
  obtain ⟨r,s,h1,h2⟩ := h
  rw [smul_smul,← add_smul] at h1 h2
  have nv : v ≠ 0 := by intro no; simp [no] at k
  have z := (smul_eq_zero.mp h2).resolve_right nv
  exact h1 (by rw [z,zero_smul])

end Pencil
end

#print axioms Pencil.Test.error_eq
#print axioms Pencil.Test.apart
#print axioms Pencil.incompatible
