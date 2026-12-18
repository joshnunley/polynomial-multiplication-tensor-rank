import DBalance

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Starting from A, each new independent generator of rank at most b
adds at most b dimensions to either support. -/
theorem extend_support (A : Submodule K (V →ₗ[K] W)) (S : Finset (V →ₗ[K] W))
    {b : ℕ} (small : ∀ M ∈ S, rk M ≤ b) :
    let U := A ⊔ span K (S : Set (V →ₗ[K] W))
    finrank K (columns U) + b * finrank K A ≤ finrank K (columns A) + b * finrank K U ∧
      finrank K (nulls A) + b * finrank K A ≤ b * finrank K U + finrank K (nulls U) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    dsimp only
    rw [coe_empty,Submodule.span_empty,sup_bot_eq]
    omega
  | @insert M S hm ih =>
    have step := ih (fun N h => small _ (mem_insert_of_mem h))
    rw [Finset.coe_insert,Submodule.span_insert,sup_comm (K ∙ M),← sup_assoc]
    let U := A ⊔ span K (S : Set (V →ₗ[K] W))
    by_cases mem : M ∈ U
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr mem)]
      exact step
    have strict : U < U ⊔ K ∙ M := lt_of_le_not_ge le_sup_left fun le =>
      mem (le (mem_sup_right (mem_span_singleton_self M)))
    have dim := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt strict))
    rw [Nat.mul_succ] at dim
    have r := small M (mem_insert_self _ _)
    unfold rk at r
    have add := Submodule.finrank_sup_add_finrank_inf_eq (columns U) M.range
    have meet := Submodule.finrank_sup_add_finrank_inf_eq (nulls U) M.ker
    have ker := M.finrank_range_add_finrank_ker
    have top := (nulls U ⊔ M.ker : Submodule K V).finrank_le
    dsimp only at step ⊢
    obtain ⟨p,q⟩ := append U M
    rw [p,q]
    unfold U at dim add meet top ⊢
    omega

theorem supports (S : Finset (V →ₗ[K] W)) {b : ℕ} (small : ∀ M ∈ S, rk M ≤ b) :
    let U := span K (S : Set (V →ₗ[K] W))
    finrank K (columns U) ≤ b * finrank K U ∧
      finrank K V ≤ b * finrank K U + finrank K (nulls U) := by
  have p : columns (⊥ : Submodule K (V →ₗ[K] W)) = ⊥ := by simp [columns]
  have q : nulls (⊥ : Submodule K (V →ₗ[K] W)) = ⊤ := by simp [nulls]
  have a := extend_support ⊥ S small
  dsimp only at a
  rw [bot_sup_eq,p,q,finrank_top,finrank_bot,finrank_bot] at a
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] using a

omit [FiniteDimensional K W] in
theorem add_bound (A B : V →ₗ[K] W) : rk (A+B) ≤ rk A + rk B := by
  have le : (A+B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.add_mem _ (mem_sup_left (mem_range_self A x)) (mem_sup_right (mem_range_self B x))
  have a := Submodule.finrank_mono le
  have b := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  unfold rk
  omega
#print axioms supports
#print axioms add_bound

variable {ι E : Type*} [AddCommGroup E] [Module K E]
variable {u v : ι → ℕ → K} {w : ι → E} {S : Finset ι} {b : ℕ → E}

abbrev width (m n : ℕ) (u v : ι → ℕ → K) (S : Finset ι) :=
  finrank K (space m n u v S)

abbrev outputRank (K : Type*) [Field K] [Fintype K] {E : Type*} [AddCommGroup E] [Module K E]
    (s : ℕ) (b : ℕ → E) :=
  rk (window K (s-Fintype.card K) (residue (Fintype.card K) b) 0)

theorem mats_small (M : MatrixSpace K m n) (h : M ∈ mats m n u v S) : rk M ≤ 2 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact diff_small _ _

variable [Fintype K]

set_option maxHeartbeats 800000 in
/-- If a group has response greater than twice its width, both matrix
supports have to be full. For a connected group this forces large width. -/
theorem Table.large (h : Table m n u v w S b)
    (hm : Fintype.card K ≤ m) (hn : Fintype.card K ≤ n)
    (rich : 2 * width m n u v S < outputRank K (m+n) b)
    (joined : Joined (mats m n u v S)) :
    max m n ≤ 2 * width m n u v S ∧ m+n < 3 * width m n u v S := by
  let U := space m n u v S
  have a := supports (mats m n u v S) mats_small
  change finrank K (columns U) ≤ 2 * finrank K U ∧
    finrank K (Vec K n) ≤ 2 * finrank K U + finrank K (nulls U) at a
  rw [dim_vec] at a
  change 2 * finrank K U < rk (window K (m+n-Fintype.card K)
    (residue (Fintype.card K) b) 0) at rich
  have r : finrank K (nulls U) = 0 := by
    by_contra! g
    have z := h.loss hm (nulls U) (Nat.pos_of_ne_zero g) (by
      intro i hi y hy x
      rw [(mem_nulls U y).mp hy _ (diff_in hi)]
      rfl)
    omega
  have e := Subspace.finrank_add_finrank_dualCoannihilator_eq (columns U)
  rw [dim_vec] at e
  have l : finrank K (columns U) = m := by
    by_contra! g
    have z := h.rows hn (columns U).dualCoannihilator (by omega) (by
      intro i hi x hx y
      exact (Submodule.mem_dualCoannihilator x).mp hx _
        (ranges U _ (diff_in hi) (mem_range_self _ y)))
    omega
  have field := Fintype.one_lt_card (α:=K)
  have dn : U ≠ ⊥ := by
    intro e
    have g : finrank K U = 0 := by rw [e,finrank_bot]
    omega
  have c := joined_bound (mats m n u v S) mats_small joined dn
  change size U + 1 ≤ 3 * finrank K U ∨ size U ≤ 2 * finrank K U + 2 at c
  unfold size at c
  rw [l,r,dim_vec] at c
  have cap := (window K (m+n-Fintype.card K) (residue (Fintype.card K) b) 0).finrank_range_le
  rw [dim_vec] at cap
  unfold rk at rich
  change max m n ≤ 2 * finrank K U ∧ m+n < 3 * finrank K U
  omega

#print axioms Table.large

end ShiftSpace
end
