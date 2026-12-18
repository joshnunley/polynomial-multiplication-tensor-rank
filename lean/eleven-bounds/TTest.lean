import TLimit
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


abbrev Two := Vec F 2

structure Test (s r : A) where
  c : A
  π : O →ₗ[F] Two
  op : Two →ₗ[F] Two
  kill : ∀ y, π (product s y) = 0
  move : ∀ y, π (product c y) = op (π (product r y))
  eig : ∀ v : Two, ∀ d : F, op v = d • v → v 0 = 0
  sees : ∃ y, π (product r y) 0 ≠ 0

theorem Circuit.vector (D : Circuit) (x : A) (y : B) :
    product x y = ∑ j, (D.u j x * D.v j y) • D.w j := by
  funext i
  simpa [sum_apply] using D.law x y i

variable {D : Circuit} {G : Arrangement D} {i : Four}

def Test.diff {s r : A} (p : Test s r) (D : Circuit) (j : I) : Two :=
  D.u j r • p.op (p.π (D.w j)) - D.u j p.c • p.π (D.w j)

theorem Test.relation {s r : A} (p : Test s r) (D : Circuit) (y : B) :
    (∑ j, D.v j y • p.diff D j) = 0 := by
  have h := p.move y
  rw [D.vector,D.vector] at h
  simp only [map_sum,map_smul] at h
  simp only [diff,smul_sub,smul_smul,sum_sub_distrib,mul_comm (D.v _ y)]
  exact sub_eq_zero.mpr h.symm

theorem Test.silent (p : Test (G.x i) (G.x 2)) {j : I} (hj : j ∉ G.spare)
    (he : G.owner j ≠ i) : p.π (D.w j) = 0 := by
  have tight : weight D.u (G.x i) = 9 := by
    rw [← TightImages.active_card,G.full,G.live_size]
  obtain ⟨y,_,hy⟩ := TightImages.output D.law (G.inj i) tight j
    ((G.active_iff i j).mpr ⟨hj,he⟩)
  rw [← hy,p.kill]

theorem Test.support (p : Test (G.x i) (G.x 2)) {j : I} (hj : j ∉ G.spare)
    (he : G.owner j ≠ i) : p.diff D j = 0 := by
  simp [diff,p.silent hj he]

theorem Test.hit (p : Test (G.x i) (G.x 2)) (hi : i ≠ 2) :
    ∃ j ∈ G.group i, p.diff D j ≠ 0 := by
  by_contra! no
  obtain ⟨y,hy⟩ := p.sees
  apply hy
  rw [D.vector,map_sum,sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [map_smul,Pi.smul_apply]
  by_cases hj : j ∈ G.spare
  · rw [G.blank j hj,zero_mul,zero_smul]
  by_cases he : G.owner j = i
  · have g := no j (G.mem_group.mpr ⟨hj,he⟩)
    have nz := (G.active_iff 2 j).mpr ⟨hj,he.symm ▸ hi⟩
    have ee : p.op (p.π (D.w j)) = (D.u j p.c / D.u j (G.x 2)) • p.π (D.w j) := by
      have d := sub_eq_zero.mp g
      rw [div_eq_inv_mul,mul_smul,← d,inv_smul_smul₀ nz]
    rw [p.eig _ _ ee,smul_zero]
  rw [p.silent hj he,Pi.zero_apply,smul_zero]

end Pencil
end

#print axioms Pencil.Test.relation
#print axioms Pencil.Test.support
#print axioms Pencil.Test.hit
