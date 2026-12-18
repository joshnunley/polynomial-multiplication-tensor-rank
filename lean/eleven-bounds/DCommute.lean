import DGroups
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}

theorem decompose (z : Vec F n) : z = ∑ i : Fin n, z i • atom i.val i.isLt := by
  funext j
  simp [sum_apply,atom,← Fin.ext_iff]

theorem commute_atom (A : Vec F (n+1) →ₗ[F] Pol)
    (h : ∀ y : Vec F n, A (up y) = X * A (base y))
    (i : ℕ) (hi : i < n+1) :
    A (atom i hi) = X^i * A (atom 0 (Nat.zero_lt_succ n)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : up (atom i (show i<n by omega)) = atom (i+1) hi :=
      pack_inj (by rw [raise,unit_pow,unit_pow,pow_succ'])
    have h2 : base (atom i (show i<n by omega)) = atom i (by omega) :=
      pack_inj (by rw [lower,unit_pow,unit_pow])
    rw [← h1,h,h2,ih,pow_succ',mul_assoc]

theorem commute_mul (A : Vec F (n+1) →ₗ[F] Pol)
    (h : ∀ y : Vec F n, A (up y) = X * A (base y)) (z : Vec F (n+1)) :
    A z = pack z * A (atom 0 (Nat.zero_lt_succ n)) := by
  rw [decompose z,map_sum,map_sum,sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul,map_smul,unit_pow,commute_atom A h,smul_mul_assoc]

theorem commute_zero (A : Vec F (n+1) →ₗ[F] Pol)
    (h : ∀ y : Vec F n, A (up y) = X * A (base y))
    {x : Vec F (n+1)} (hx : x ≠ 0) (g : A x = 0) (y : Vec F (n+1)) : A y = 0 := by
  rw [commute_mul A h x] at g
  rw [commute_mul A h y,(mul_eq_zero.mp g).resolve_left (pack_nz hx),mul_zero]

end Disp
end

#print axioms Disp.commute_atom
#print axioms Disp.commute_mul
#print axioms Disp.commute_zero
