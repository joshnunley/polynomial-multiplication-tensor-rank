import TIndex
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


def Factors (x y z : ℕ) :=
  digit z 0 = digit x 0 * digit y 0 ∧
  digit z 1 = digit x 1 * digit y 0 + digit x 0 * digit y 1 ∧
  digit z 2 = digit x 1 * digit y 1

instance (x y z : ℕ) : Decidable (Factors x y z) := by unfold Factors; infer_instance

theorem pair_poly (n : ℕ) : pack (word 2 n) = C (digit n 0) + C (digit n 1) * X := by
  rw [pack_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [← C_mul_X_pow_eq_monomial,word]

theorem factored {x y z : ℕ} (h : Factors x y z) :
    pack (word 3 z) = pack (word 2 x) * pack (word 2 y) := by
  rw [pair_poly,pair_poly,pack_three]
  change C (digit z 0) + C (digit z 1) * X + C (digit z 2) * X^2 = _
  rw [h.1,h.2.1,h.2.2,map_add,map_mul,map_mul,map_mul,map_mul]
  ring

theorem factor_case {n : K} (a : ℕ) (b : FourMasks) (ha : word 2 a ≠ 0)
    (h : ∀ i : Four, Factors a (b.entry i) ((table n).entry i)) :
    Arrangement.HasFactor (table n).line :=
  ⟨pack (word 2 a),pack_nz ha,fun i => ⟨word 2 (b.entry i),factored (h i)⟩⟩

theorem linear0 : Arrangement.HasFactor (table 0).line :=
  factor_case 3 ⟨1,3,4,7⟩ (by decide +kernel) (by decide +kernel)
theorem linear4 : Arrangement.HasFactor (table 4).line :=
  factor_case 1 ⟨1,3,4,7⟩ (by decide +kernel) (by decide +kernel)
theorem linear7 : Arrangement.HasFactor (table 7).line :=
  factor_case 5 ⟨2,5,8,6⟩ (by decide +kernel) (by decide +kernel)
theorem linear8 : Arrangement.HasFactor (table 8).line :=
  factor_case 4 ⟨1,3,4,7⟩ (by decide +kernel) (by decide +kernel)

end Pencil
end

#print axioms Pencil.factored
#print axioms Pencil.linear0
#print axioms Pencil.linear4
#print axioms Pencil.linear7
#print axioms Pencil.linear8
