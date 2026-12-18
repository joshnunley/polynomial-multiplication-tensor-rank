import DFull
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}

def expand (Y : Submodule F (Vec F n)) : Submodule F (Vec F (n+1)) :=
  Y.map base ⊔ Y.map up

theorem expand_gain {Y : Submodule F (Vec F n)} (h : 0 < finrank F Y) :
    finrank F Y < finrank F (expand Y) := by
  have inj : Function.Injective (base (n:=n)) := by
    intro x y e
    exact pack_inj (by rw [← lower x,e,lower])
  rw [(Submodule.equivMapOfInjective base inj Y).finrank_eq]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge le_sup_left (fun le => ?_)
  let S := univ.filter fun i : Fin n => ∃ x ∈ Y, x i ≠ 0
  have nonempty : S.Nonempty := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show Y ≠ ⊥ from fun e => (Nat.ne_of_gt h) (Submodule.finrank_eq_zero.mpr e))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,x,hx,hi⟩⟩
  let i := S.max' nonempty
  obtain ⟨x,hx,hi⟩ := (mem_filter.mp (S.max'_mem nonempty)).2
  obtain ⟨y,hy,eq⟩ := le (Submodule.mem_sup_right (show up x ∈ Y.map up from ⟨x,hx,rfl⟩))
  have same : pack y = X * pack x := by rw [← lower y,eq,raise]
  have nz : (pack y).coeff (i.val+1) ≠ 0 := by rw [same,coeff_X_mul,pack_coeff]; exact hi
  by_cases hj : i.val + 1 < n
  · let j : Fin n := ⟨i.val+1,hj⟩
    have hyj : y j ≠ 0 := by rw [← pack_coeff y j]; exact nz
    have hji : j ≤ i := S.le_max' j (mem_filter.mpr ⟨mem_univ _,y,hy,hyj⟩)
    exact (Nat.not_succ_le_self i.val) hji
  exact nz (high y _ (by omega))

theorem dimensions {d e f : Map m n} (p : Frame d e f) :
    n ≤ finrank F (expand d.ker) + 1 ∧
    n ≤ finrank F (expand (e.ker ⊓ f.ker)) + 3 := by
  have h := p.wide
  have k := p.second.meet p.third
  have q := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Vec F n) (V₂:=Form F m) d
  have l := p.first
  unfold small at l
  rw [dim_vec] at h k q
  have h1 := expand_gain (Y:=d.ker) (by omega)
  have h2 := expand_gain (Y:=e.ker ⊓ f.ker) (by omega)
  omega

end Disp
end

#print axioms Disp.expand_gain
#print axioms Disp.dimensions
