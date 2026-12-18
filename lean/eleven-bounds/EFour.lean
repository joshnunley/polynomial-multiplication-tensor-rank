import EDual
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


open ExactShortProducts

variable {p a b r : ℕ} [Fact p.Prime]

theorem pad (h : r ∈ ExactShortProducts.costs p a b) :
    r+1 ∈ ExactShortProducts.costs p a b := by
  obtain ⟨U,V,W,h⟩ := h
  refine ⟨Fin.cons 0 U,Fin.cons 0 V,Fin.cons 0 W,?_⟩
  intro x y k hk
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,LinearMap.zero_apply,zero_mul,zero_add]
  exact h x y k hk

theorem pad_to {s : ℕ} (h : r ∈ ExactShortProducts.costs p a b) (le : r ≤ s) :
    s ∈ ExactShortProducts.costs p a b := by
  induction le with
  | refl => exact h
  | step _ ih => exact pad ih

theorem swap_cost (h : r ∈ ExactShortProducts.costs p a b) :
    r ∈ ExactShortProducts.costs p b a := by
  obtain ⟨U,V,W,h⟩ := h
  refine ⟨V,U,W,?_⟩
  intro x y k hk
  rw [show conv x y k = conv y x k by
        unfold conv
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.add_comm,mul_comm],
      h y x k (by omega)]
  exact sum_congr rfl fun i _ => by rw [mul_comm (V i x)]

theorem symmetry (p a b : ℕ) [Fact p.Prime] :
    ExactShortProducts.costs p a b = ExactShortProducts.costs p b a :=
  Set.ext fun _ => ⟨swap_cost,swap_cost⟩

theorem no_sixteen : 16 ∉ ExactShortProducts.costs 2 4 8 := by
  rintro ⟨U,V,W,h⟩
  let P : Program := ⟨U,V,fun i k => W i k,fun x y k => h x y k k.isLt⟩
  obtain ⟨Q,hQ⟩ := P.ordered
  exact hQ.dual_contradiction

theorem binary_four : IsLeast (ExactShortProducts.costs 2 4 8) 17 := by
  refine ⟨attainable rfl ElevenProducts.upper2_4,?_⟩
  intro r hr
  by_contra! lt
  exact no_sixteen (pad_to hr (by omega))

theorem binary_eight : IsLeast (ExactShortProducts.costs 2 8 4) 17 := by
  rw [symmetry]
  exact binary_four

end ElevenBound
end

#print axioms ElevenBound.pad_to
#print axioms ElevenBound.symmetry
#print axioms ElevenBound.no_sixteen
#print axioms ElevenBound.binary_four
#print axioms ElevenBound.binary_eight
