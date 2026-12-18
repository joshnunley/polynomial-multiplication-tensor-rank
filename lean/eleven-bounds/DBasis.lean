import DSplit
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]

theorem grow {U : Submodule F X} {x : X} (h : x ∉ U) :
    finrank F U < finrank F (U ⊔ line x : Submodule F X) := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge le_sup_left
    (fun k => h ((Submodule.span_singleton_le_iff_mem x U).mp (le_trans le_sup_right k)))

theorem choose_three (A : I → X) (U : Submodule F X) (h : finrank F U ≤ 3) (inU : ∀ i, A i ∈ U) :
    ∃ i j k, ∀ l, A l ∈ (line (A i) ⊔ line (A j) ⊔ line (A k) : Submodule F X) := by
  by_cases zero : ∀ i, A i = 0
  · exact ⟨0,0,0,fun l => by rw [zero l]; exact Submodule.zero_mem _⟩
  push Not at zero
  obtain ⟨i,hi⟩ := zero
  by_cases one : ∀ l, A l ∈ line (A i)
  · exact ⟨i,i,i,fun l => by rw [sup_idem,sup_idem]; exact one l⟩
  push Not at one
  obtain ⟨j,hj⟩ := one
  by_cases two : ∀ l, A l ∈ line (A i) ⊔ line (A j)
  · exact ⟨i,j,j,fun l => by rw [sup_assoc,sup_idem]; exact two l⟩
  push Not at two
  obtain ⟨k,hk⟩ := two
  have hu (t : I) : line (A t) ≤ U :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (inU t)
  have h1 := grow (U:=⊥) (x:=A i) (fun e => hi e)
  rw [bot_sup_eq,finrank_bot] at h1
  have h2 := grow hj
  have h3 := grow hk
  have eq := Submodule.eq_of_le_of_finrank_le (sup_le (sup_le (hu i) (hu j)) (hu k)) (by omega)
  exact ⟨i,j,k,fun l => eq.symm ▸ inU l⟩

variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
variable {d e f : V →ₗ[F] W}

theorem basis (A : I → V →ₗ[F] W) (U : Submodule F (V →ₗ[F] W)) (h : finrank F U ≤ 3)
    (inU : ∀ i, A i ∈ U) : ∃ i j k, Cover A (A i) (A j) (A k) := by
  obtain ⟨i,j,k,H⟩ := choose_three A U h inU
  refine ⟨i,j,k,fun l => ?_⟩
  obtain ⟨s,hs,z,hz,eq⟩ := Submodule.mem_sup.mp (H l)
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,eq.symm⟩

end Disp
end

#print axioms Disp.choose_three
#print axioms Disp.basis
