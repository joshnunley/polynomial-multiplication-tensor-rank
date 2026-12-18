import DFormula
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}
variable (D : Formula m n)

def Formula.part (S : Finset I) (x : Vec F (m+1)) : Vec F (n+1) →ₗ[F] Pol where
  toFun y := ∑ i ∈ S, (D.u i x * D.v i y) • D.w i
  map_add' y z := by simp [mul_add,add_smul,sum_add_distrib]
  map_smul' a y := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm, mul_smul]

theorem Formula.full (x : Vec F (m+1)) (y : Vec F (n+1)) :
    D.part univ x y = pack x * pack y := (D.law x y).symm

def Formula.row (k : ℕ) (i : I) : F := (D.w i).coeff k

def Formula.rowSum (S : Finset I) (k : ℕ) : Map m n :=
  ∑ i ∈ S, D.row k i • D.delta i

theorem Formula.diff (S : Finset I) (k : ℕ) (x : Vec F m) (y : Vec F n) :
    D.rowSum S k y x =
      (D.part S (up x) (base y)).coeff k - (D.part S (base x) (up y)).coeff k := by
  change _ = (∑ i ∈ S, (D.u i (up x) * D.v i (base y)) • D.w i).coeff k -
    (∑ i ∈ S, (D.u i (base x) * D.v i (up y)) • D.w i).coeff k
  rw [finsetSum_coeff,finsetSum_coeff,← sum_sub_distrib]
  simp only [rowSum,LinearMap.sum_apply,LinearMap.smul_apply,delta_eq,row,coeff_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

theorem Formula.relation (k : ℕ) : D.rowSum univ k = 0 := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  rw [D.diff,D.full,D.full,raise,raise,lower,lower, mul_assoc,mul_left_comm X,sub_self]
  rfl

def Formula.weights : (I → F) →ₗ[F] Map m n where
  toFun z := ∑ i, z i • D.delta i
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' a b := by simp [mul_smul,Finset.smul_sum]

theorem Formula.member (i : I) : D.delta i ∈ D.weights.range := by
  refine ⟨fun j => if j=i then 1 else 0,?_⟩
  change ∑ j, (if j=i then (1:F) else 0) • D.delta j = _
  simp [ite_smul]

end Disp
end

#print axioms Disp.Formula.diff
#print axioms Disp.Formula.relation
#print axioms Disp.Formula.member
