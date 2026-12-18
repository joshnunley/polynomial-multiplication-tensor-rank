import DBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}

theorem high (x : Vec F n) (i : ℕ) (h : n ≤ i) : (pack x).coeff i = 0 := by
  have ne (j : Fin n) : j.val ≠ i := by omega
  simp [pack_apply,finsetSum_coeff,coeff_monomial,ne]

def base : Vec F n →ₗ[F] Vec F (n+1) where
  toFun x i := (pack x).coeff i.val
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp [coeff_smul]

def up : Vec F n →ₗ[F] Vec F (n+1) where
  toFun x i := (X * pack x).coeff i.val
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [coeff_smul]

@[simp] theorem lower (x : Vec F n) : pack (base x) = pack x := by
  ext i
  by_cases hi : i < n+1
  · exact pack_coeff (base x) ⟨i,hi⟩
  rw [high _ _ (by omega),high _ _ (by omega)]

@[simp] theorem raise (x : Vec F n) : pack (up x) = X * pack x := by
  ext i
  by_cases hi : i < n+1
  · exact pack_coeff (up x) ⟨i,hi⟩
  cases i with
  | zero => omega
  | succ i => rw [high _ _ (by omega),coeff_X_mul, high _ _ (by omega)]

def atom (i : ℕ) (_ : i < n) : Vec F n := fun j => if j.val = i then 1 else 0

@[simp] theorem unit_pow (i : ℕ) (h : i < n) : pack (atom i h) = X ^ i := by
  ext k
  rw [coeff_X_pow]
  by_cases hk : k < n
  · exact pack_coeff (atom i h) ⟨k,hk⟩
  rw [high _ _ (by omega),if_neg (by omega)]

theorem pack_product (h : m+n=10) (x : Vec F (m+1)) (y : Vec F (n+1)) :
    pack (fun k : Fin 11 => conv x y k) = pack x * pack y := by
  ext i
  rw [pack_apply,pack_apply,pack_apply]
  simp only [sum_mul,mul_sum,finsetSum_coeff,monomial_mul_monomial,coeff_monomial]
  by_cases hi : i < 11
  · rw [sum_eq_single (⟨i,hi⟩ : Fin 11)]
    · unfold conv
      rw [sum_comm,if_pos rfl]
    · intro j _ hj
      exact if_neg (fun e => hj (Fin.ext e))
    · simp
  · have g (j : Fin 11) : j.val ≠ i := by omega
    have g' (k : Fin (m+1)) (j : Fin (n+1)) : k.val + j.val ≠ i := by omega
    simp [g,g']

theorem dim_vec (n : ℕ) : finrank F (Vec F n) = n := by simp [Vec]

theorem dim_form (n : ℕ) : finrank F (Form F n) = n := by
  exact Subspace.dual_finrank_eq.trans (dim_vec n)

end Disp
end

#print axioms Disp.lower
#print axioms Disp.raise
#print axioms Disp.unit_pow
#print axioms Disp.pack_product
#print axioms Disp.dim_form
