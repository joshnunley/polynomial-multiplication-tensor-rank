import DCommute
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}
variable (D : Formula m n)
variable {d e f : Map m n}

theorem Formula.disjoint (hm : 4 ≤ m) (s : Split D.delta d e f) :
    (expand d.ker ⊓ expand (e.ker ⊓ f.ker) : Submodule F (Vec F (n+1))) = ⊥ := by
  apply bot_unique
  intro z hz
  let t := polyvec (m+1) 0 (by omega)
  have ht : pack t = cubic 0 := polyvec_spec _ _
  have q := D.left (d:=d) ht hm hz.1
  rw [D.right s ht hm hz.2] at q
  exact pack_inj (((mul_eq_zero.mp q).resolve_left (cubic_ne 0)).trans (map_zero pack).symm)

theorem Formula.complement (hm : 4 ≤ m) (p : Frame d e f) (s : Split D.delta d e f) :
    n = 5 ∧ m = 5 ∧ expand d.ker ⊔ expand (e.ker ⊓ f.ker) = ⊤ := by
  obtain ⟨h1,h2⟩ := dimensions p
  have h := (expand d.ker).finrank_sup_add_finrank_inf_eq (expand (e.ker ⊓ f.ker))
  rw [Submodule.finrank_eq_zero.mpr (D.disjoint hm s)] at h
  have k := (expand d.ker ⊔ expand (e.ker ⊓ f.ker) : Submodule F (Vec F (n+1))).finrank_le
  have hn := p.wide
  have size := p.size
  rw [dim_vec] at k hn size
  rw [dim_form] at size
  refine ⟨by omega,by omega,Submodule.eq_of_le_of_finrank_le le_top ?_⟩
  rw [finrank_top,dim_vec]
  omega

theorem Formula.second_shift (hm : 5 ≤ m) (s : Split D.delta d e f)
    (htop : expand d.ker ⊔ expand (e.ker ⊓ f.ker) = ⊤)
    (x : Vec F m) (hx : pack x = cubic 0) (z : Vec F (n+1)) :
    D.part (D.group d) (up x) z = X * D.part (D.group d) (base x) z := by
  have h0 : pack (base x) = cubic 0 := (lower x).trans hx
  have h1 : pack (up x) = cubic 1 := by rw [raise,hx,cubic_step]
  have hz : z ∈ expand d.ker ⊔ expand (e.ker ⊓ f.ker) := by rw [htop]; trivial
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,map_add,D.left h1 hm hu,D.left h0 (by omega) hu,D.right s h1 hm hv,
    D.right s h0 (by omega) hv,zero_add,zero_add,cubic_step,mul_assoc]

theorem Formula.no_split (hm : 4 ≤ m) (p : Frame d e f) (s : Split D.delta d e f) : False := by
  obtain ⟨hn,h,htop⟩ := D.complement hm p s
  let x := polyvec m 0 (by omega)
  have hx : pack x = cubic 0 := polyvec_spec _ _
  have h0 : pack (base x) = cubic 0 := (lower x).trans hx
  let A := D.part (D.group d) (base x)
  have hA : ∀ y : Vec F n, A (up y) = X * A (base y) := by
    intro y
    unfold A
    rw [← D.shift p s,D.second_shift h.ge s htop x hx]
  obtain ⟨h1,h2⟩ := dimensions p
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show expand d.ker ≠ ⊥ from fun e => by rw [Submodule.finrank_eq_zero.mpr e] at h1; omega)
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show expand (e.ker ⊓ f.ker) ≠ ⊥ from fun g => by rw [Submodule.finrank_eq_zero.mpr g] at h2; omega)
  have eq := commute_zero A hA hne (D.left h0 hm hu) v
  unfold A at eq
  rw [D.right s h0 hm hv] at eq
  exact mul_ne_zero (cubic_ne 0) (pack_nz hv') eq

end Disp
end

#print axioms Disp.Formula.disjoint
#print axioms Disp.Formula.complement
#print axioms Disp.Formula.second_shift
#print axioms Disp.Formula.no_split
