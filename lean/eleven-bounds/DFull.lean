import DCubic
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}
variable (D : Formula m n)

theorem Formula.joint (hm : 3 ≤ m) (y : Vec F n) (hy : ∀ i, D.delta i y = 0) : y = 0 := by
  let x := polyvec (m+1) 0 (by omega)
  have hx : pack x = cubic 0 := polyvec_spec _ _
  have eq : pack x * pack (base y) = 0 := by
    rw [D.law]
    apply sum_eq_zero
    intro i _
    rw [D.kill_base _ (hy i) hx hm,zero_smul]
  rw [hx,lower] at eq
  exact pack_inj (((mul_eq_zero.mp eq).resolve_left (cubic_ne 0)).trans (map_zero pack).symm)

theorem Formula.dual (hn : 3 ≤ n) (U : Submodule F (Form F m))
    (h : ∀ i y, D.delta i y ∈ U) : U = ⊤ := by
  apply top_unique
  intro w _
  by_contra bad
  obtain ⟨l,hw,hl⟩ := Submodule.exists_le_ker_of_notMem bad
  obtain ⟨x,hx⟩ := (Module.evalEquiv F (Vec F m)).surjective l
  have eq (u : Form F m) : u x = l u := DFunLike.congr_fun hx u
  have gx : x = 0 := by
    apply D.swap.joint hn
    intro i
    apply LinearMap.ext
    intro y
    have g : D.delta i y x = 0 := (eq _).trans (hl (h i y))
    rw [D.delta_eq] at g
    rw [D.swap.delta_eq]
    change D.v i (up y) * D.u i (base x) - D.v i (base y) * D.u i (up x) = 0
    rw [mul_comm,mul_comm (D.v i (base y)),sub_eq_zero,(sub_eq_zero.mp g)]
  exact hw ((eq w).symm.trans (by rw [gx,map_zero]))

theorem Formula.frame (sz : m+n=10) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    ∃ d e f, Frame d e f ∧ Split D.delta d e f := by
  obtain ⟨i,j,k,c⟩ := D.cover sz
  apply Frame.split _ c D.thin
  refine ⟨D.thin i,D.thin j,D.thin k,?_,?_,?_,?_⟩
  · intro y hy1 hy2 hy3
    apply D.joint hm
    intro l
    obtain ⟨a,b,t,eq⟩ := c l
    simp [eq,hy1,hy2,hy3]
  · apply D.dual (by omega)
    intro l y
    obtain ⟨a,b,t,eq⟩ := c l
    rw [eq,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply]
    apply Submodule.add_mem
    · apply Submodule.mem_sup_left
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left ((D.delta i).range.smul_mem a ⟨_,rfl⟩)
      · exact Submodule.mem_sup_right ((D.delta j).range.smul_mem b ⟨_,rfl⟩)
    · exact Submodule.mem_sup_right ((D.delta k).range.smul_mem t ⟨_,rfl⟩)
  · rw [dim_vec,dim_form,Nat.add_comm,sz]
  · rw [dim_vec]; exact hn

theorem Formula.no_wide (D' : Formula 3 7) : False := by
  obtain ⟨d,e,f,p,_⟩ := D'.frame rfl le_rfl (by decide)
  have h := p.narrow
  rw [dim_vec] at h
  omega

end Disp
end

#print axioms Disp.Formula.joint
#print axioms Disp.Formula.dual
#print axioms Disp.Formula.frame
#print axioms Disp.Formula.no_wide
