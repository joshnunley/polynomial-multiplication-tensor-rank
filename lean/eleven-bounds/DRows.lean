import DRelations
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}
variable (D : Formula m n)

theorem Formula.monomial (h : m+n=10) (k : Fin 11) :
    ∃ z : I → F, ∀ l : Fin 11, ∑ i, z i * D.row l.val i = if l=k then 1 else 0 := by
  let i := min m k.val
  let j := k.val - i
  have hi : i < m+1 := by unfold i; omega
  have hj : j < n+1 := by unfold j i; omega
  have eq : i+j=k.val := by unfold j i; omega
  let x := atom i hi
  let y := atom j hj
  refine ⟨fun a => D.u a x * D.v a y,fun l => ?_⟩
  have e := congrArg (fun p : Pol => p.coeff l) (D.law x y)
  simp only [x,y,unit_pow,← pow_add,eq,coeff_X_pow,finsetSum_coeff,coeff_smul,smul_eq_mul,
    ← Fin.ext_iff] at e
  exact e.symm

theorem Formula.free (h : m+n=10) : LinearIndependent F (fun k : Fin 11 => D.row k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha k
  obtain ⟨z,hz⟩ := D.monomial h k
  have eq (i : I) : ∑ l, a l * D.row l.val i = 0 := by
    simpa [sum_apply] using congrFun ha i
  calc
    a k = ∑ l, a l * (if l=k then (1:F) else 0) := by simp
    _ = ∑ l, ∑ i, z i * (a l * D.row l.val i) := by
      apply sum_congr rfl
      intro l _
      rw [← hz l,mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_left_comm]
    _ = 0 := by rw [sum_comm]; simp [← mul_sum,eq]

theorem Formula.low (h : m+n=10) : finrank F D.weights.range ≤ 3 := by
  let rows : Fin 11 → ↥D.weights.ker := fun i => ⟨D.row i,D.relation i⟩
  have ind : LinearIndependent F rows := LinearIndependent.of_comp D.weights.ker.subtype (D.free h)
  have le := ind.fintype_card_le_finrank
  have q := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=I → F) (V₂:=Map m n) D.weights
  rw [finrank_pi,Fintype.card_fin] at q
  rw [Fintype.card_fin] at le
  omega

theorem Formula.cover (h : m+n=10) :
    ∃ i j k, Cover D.delta (D.delta i) (D.delta j) (D.delta k) :=
  basis D.delta D.weights.range (D.low h) D.member

end Disp
end

#print axioms Disp.Formula.free
#print axioms Disp.Formula.low
#print axioms Disp.Formula.cover
