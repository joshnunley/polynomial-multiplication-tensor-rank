import DWindow
import Mathlib.Tactic.Ring
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

abbrev MatrixSpace (K : Type*) [Field K] (m n : ℕ) := Vec K n →ₗ[K] Dual K (Vec K m)

def diff (m n : ℕ) (u v : ℕ → K) : MatrixSpace K m n :=
  (window K n v 0).smulRight (window K m u 1) -
  (window K n v 1).smulRight (window K m u 0)

theorem diff_apply (u v : ℕ → K) (x : Vec K m) (y : Vec K n) :
    diff m n u v y x =
      (window K m u 1 x) * (window K n v 0 y) -
      (window K m u 0 x) * (window K n v 1 y) := by
  simp [diff,mul_comm]

theorem diff_small (u v : ℕ → K) : rk (diff m n u v) ≤ 2 := by
  let R : Finset (Dual K (Vec K m)) := {window K m u 1, window K m u 0}
  have s : (diff m n u v).range ≤ span K (R : Set (Dual K (Vec K m))) := by
    rintro _ ⟨x,rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ (subset_span (show window K m u 1 ∈ R by simp [R])))
      (Submodule.smul_mem _ _ (subset_span (show window K m u 0 ∈ R by simp [R])))
  apply (Submodule.finrank_mono s).trans
  apply (finrank_span_finset_le_card R).trans
  exact (card_insert_le _ _).trans (by simp)

def unitVec (K : Type*) [Field K] (n i : ℕ) : Vec K n :=
  fun j => if j.val = i then 1 else 0

theorem window_unit (f : ℕ → K) (t i : ℕ) (hi : i < n) :
    window K n f t (unitVec K n i) = f (t+i) := by
  rw [window_apply, Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
  · simp [unitVec]
  · intro j _ ne
    simp [unitVec,show j.val ≠ i from fun e => ne (Fin.ext e)]
  · simp

theorem diff_unit (u v : ℕ → K) (i j : ℕ) (hi : i < m) (hj : j < n) :
    diff m n u v (unitVec K n j) (unitVec K m i) = u (i+1)*v j - u i*v (j+1) := by
  rw [diff_apply,window_unit _ _ _ hi,window_unit _ _ _ hj,window_unit _ _ _ hi,
    window_unit _ _ _ hj,Nat.zero_add,Nat.zero_add,Nat.add_comm 1 i,Nat.add_comm 1 j]

/-- On a common right kernel vector, a surviving left form is evaluation
up to scale. Hence it kills all shifts of t^q-t in the input range. -/
theorem killed [Fintype K] (u v : ℕ → K) (y : Vec K n)
    (h : ∀ x : Vec K m, diff m n u v y x = 0)
    (i : ℕ) (hi : i + Fintype.card K ≤ m) :
    (u (i+Fintype.card K) - u (i+1)) * window K n v 0 y = 0 := by
  by_cases e : window K n v 0 y = 0
  · rw [e,mul_zero]
  let a := window K n v 1 y / window K n v 0 y
  have step (j : ℕ) (hj : j < m) : u (j+1) = u j * a := by
    have t := h (unitVec K m j)
    rw [diff_apply,window_unit _ _ _ hj,window_unit _ _ _ hj,
      Nat.zero_add,Nat.add_comm 1 j,sub_eq_zero] at t
    rw [show a = _ from rfl,← mul_div_assoc]
    exact (eq_div_iff e).mpr t
  have iterate (j : ℕ) (hj : i+j ≤ m) : u (i+j) = u i * a^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc,step _ (by omega),ih (by omega),pow_succ,mul_assoc]
  have pos := Fintype.card_pos (α:=K)
  rw [iterate _ hi,FiniteField.pow_card,step i (by omega),sub_self,zero_mul]

#print axioms diff_small
#print axioms killed

end ShiftSpace
end
