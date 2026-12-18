import DComponent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
variable {m n q : ℕ}

theorem dim_vec (K : Type*) [Field K] (n : ℕ) : finrank K (Vec K n) = n := by simp [Vec]

variable {E : Type*} [AddCommGroup E] [Module K E]

def window (K : Type*) [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    (n : ℕ) (f : ℕ → E) (i : ℕ) : Vec K n →ₗ[K] E where
  toFun y := ∑ j : Fin n, y j • f (i+j.val)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul,Finset.smul_sum]

theorem window_apply (n : ℕ) (f : ℕ → E) (i : ℕ) (y : Vec K n) :
    window K n f i y = ∑ j : Fin n, y j • f (i+j.val) := rfl

def base : Vec K n →ₗ[K] Vec K (n+1) where
  toFun y := Fin.snoc y 0
  map_add' x y := by ext j; cases j using Fin.lastCases <;> simp
  map_smul' c x := by ext j; cases j using Fin.lastCases <;> simp

def up : Vec K n →ₗ[K] Vec K (n+1) where
  toFun y := Fin.cons 0 y
  map_add' x y := by ext j; cases j using Fin.cases <;> simp
  map_smul' c x := by ext j; cases j using Fin.cases <;> simp

@[simp] theorem base_cast (y : Vec K n) (i : Fin n) : base y i.castSucc = y i :=
  by simp [base]
@[simp] theorem base_last (y : Vec K n) : base y (Fin.last n) = 0 :=
  by simp [base]
@[simp] theorem up_succ (y : Vec K n) (i : Fin n) : up y i.succ = y i := rfl
@[simp] theorem up_zero (y : Vec K n) : up y 0 = 0 := rfl

theorem base_injective : Function.Injective (base (K:=K) (n:=n)) := by
  intro x y e
  funext i
  rw [← base_cast x i,e,base_cast]

theorem window_base (f : ℕ → E) (i : ℕ) (y : Vec K n) :
    window K (n+1) f i (base y) = window K n f i y := by
  rw [window_apply,Fin.sum_univ_castSucc]
  simp [window_apply]

theorem window_up (f : ℕ → E) (i : ℕ) (y : Vec K n) :
    window K (n+1) f i (up y) = window K n f (i+1) y := by
  rw [window_apply,Fin.sum_univ_succ]
  simp [window_apply,Nat.add_assoc,Nat.add_comm 1]

def expand (Y : Submodule K (Vec K n)) :=
  Y.map base ⊔ Y.map up

theorem expand_gain {Y : Submodule K (Vec K n)} (h : 0 < finrank K Y) :
    finrank K Y < finrank K (expand Y) := by
  rw [(Submodule.equivMapOfInjective base base_injective Y).finrank_eq]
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
  have nz : base y i.succ ≠ 0 := by rw [eq,up_succ]; exact hi
  by_cases hj : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,hj⟩
    have e : i.succ = j.castSucc := Fin.ext rfl
    rw [e,base_cast] at nz
    have bad : j ≤ i := S.le_max' j (mem_filter.mpr ⟨mem_univ _,y,hy,nz⟩)
    exact (Nat.not_succ_le_self i.val) bad
  · rw [show i.succ = Fin.last n by apply Fin.ext; simp; omega,base_last] at nz
    exact nz rfl

/-- If all n-coordinate windows kill Y, the kernel on the full sequence
contains Y and all its shifts. Each new position supplies a dimension. -/
theorem window_bound (f : ℕ → E) (Y : Submodule K (Vec K n)) (h : 0 < finrank K Y)
    (r : ℕ) (kill : ∀ i ≤ r, ∀ y ∈ Y, window K n f i y = 0) :
    rk (window K (n+r) f 0) + finrank K Y ≤ n := by
  induction r generalizing n with
  | zero =>
    have a : Y ≤ LinearMap.ker (window K n f 0) := fun y hy => kill 0 le_rfl y hy
    have b := (window K n f 0).finrank_range_add_finrank_ker
    rw [dim_vec] at b
    exact (Nat.add_le_add_left (Submodule.finrank_mono a) _).trans b.le
  | succ r ih =>
    have g := expand_gain h
    have step := ih (expand Y) (by omega) (by
      intro i hi z hz
      obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add,window_base,window_up,kill _ (by omega) _ hx,kill _ (by omega) _ hy,zero_add])
    rw [show n+1+r = n+(r+1) by omega] at step
    omega

#print axioms window_bound

end ShiftSpace
end
