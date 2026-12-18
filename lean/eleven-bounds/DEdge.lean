import DNeed

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem preimage_cost (f : V →ₗ[K] W) (S : Submodule K W) :
    finrank K V + finrank K S ≤ finrank K W + finrank K (S.comap f) := by
  have h := (S.mkQ.comp f).finrank_range_add_finrank_ker
  have a := (S.mkQ.comp f).range.finrank_le
  have b := S.finrank_quotient_add_finrank
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at h
  omega

/-- A rank-one generator can be tested twice on successive shifts.
Start with all such generators, then extend by those of rank two. -/
theorem double_test (S : Finset (MatrixSpace K m (n+1)))
    (small : ∀ M ∈ S, rk M ≤ 2) :
    ∃ Y : Submodule K (Vec K n),
      n ≤ 2 * finrank K (span K (S : Set (MatrixSpace K m (n+1)))) + finrank K Y ∧
      ∀ y ∈ Y, ∀ M ∈ S, M (base y) = 0 ∧ (rk M ≤ 1 → M (up y) = 0) := by
  let T := S.filter fun M => rk M ≤ 1
  let A := span K (T : Set (MatrixSpace K m (n+1)))
  let U := span K (S : Set (MatrixSpace K m (n+1)))
  have le : A ≤ U := Submodule.span_mono (filter_subset _ _)
  let X := (nulls U).comap base
  let Z := (nulls A).comap up
  refine ⟨X ⊓ Z,?_,fun y hy M h => ⟨(mem_nulls U _).mp hy.1 M (subset_span h),
    fun r => (mem_nulls A _).mp hy.2 M (subset_span (show M ∈ T from mem_filter.mpr ⟨h,r⟩))⟩⟩
  have one := (supports T (b:=1) (fun M h => (mem_filter.mp h).2)).2
  have two := (extend_support A S small).2
  change finrank K (Vec K (n+1)) ≤ 1 * finrank K A + finrank K (nulls A) at one
  change finrank K (nulls A) + 2 * finrank K A ≤
    2 * finrank K ↥(A ⊔ U) + finrank K (nulls (A ⊔ U)) at two
  rw [sup_eq_right.mpr le] at two
  have h := preimage_cost base (nulls U)
  have g := preimage_cost up (nulls A)
  have c := Submodule.finrank_sup_add_finrank_inf_eq X Z
  have b := (X ⊔ Z : Submodule K (Vec K n)).finrank_le
  rw [dim_vec] at one b
  rw [dim_vec,dim_vec] at h g
  change n ≤ 2 * finrank K U + finrank K ↥(X ⊓ Z)
  unfold X Z at c b ⊢
  omega

#print axioms double_test

variable [Fintype K]

theorem edge_killed (u v : ℕ → K) (y : Vec K n) (h : m+1 = Fintype.card K)
    (a : diff m (n+1) u v (base y) = 0)
    (b : rk (diff m (n+1) u v) ≤ 1 → diff m (n+1) u v (up y) = 0) :
    u m * window K n v 1 y = u 1 * window K n v 0 y := by
  have q := Fintype.one_lt_card (α:=K)
  have step (j : ℕ) (hj : j < m) :
      u (j+1) * window K n v 0 y = u j * window K n v 1 y := by
    have t := LinearMap.congr_fun a (unitVec K m j)
    rw [diff_apply,window_base,window_base,window_unit _ _ _ hj,
      window_unit _ _ _ hj,Nat.zero_add,Nat.add_comm 1 j,LinearMap.zero_apply,sub_eq_zero] at t
    exact t
  by_cases e : window K n v 0 y = 0
  · rw [e,mul_zero]
    by_cases f : window K n v 1 y = 0
    · rw [f,mul_zero]
    have z : window K m u 0 = 0 := by
      apply LinearMap.ext
      intro x
      have t := LinearMap.congr_fun a x
      rw [diff_apply,window_base,window_base,e,mul_zero,zero_sub,
        LinearMap.zero_apply,neg_eq_zero] at t
      exact (mul_eq_zero.mp t).resolve_right f
    have one : rk (diff m (n+1) u v) ≤ 1 := by
      have inc : (diff m (n+1) u v).range ≤ K ∙ window K m u 1 := by
        rintro _ ⟨x,rfl⟩
        simp only [diff,LinearMap.sub_apply,LinearMap.smulRight_apply,z,smul_zero,sub_zero]
        exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
      apply (Submodule.finrank_mono inc).trans
      by_cases nz : window K m u 1 = 0
      · rw [nz,span_singleton_eq_bot.mpr rfl,finrank_bot]; decide
      · exact (finrank_span_singleton nz).le
    have t := LinearMap.congr_fun (b one) (unitVec K m (m-1))
    rw [diff_apply,z,LinearMap.zero_apply,zero_mul,sub_zero,window_up,Nat.zero_add,
      window_unit _ _ _ (by omega),show 1+(m-1)=m by omega] at t
    exact t
  let c := window K n v 1 y / window K n v 0 y
  have mul (j : ℕ) (hj : j < m) : u (j+1) = u j * c := by
    unfold c
    rw [← mul_div_assoc]
    exact (eq_div_iff e).mpr (step j hj)
  have power (j : ℕ) (hj : j ≤ m) : u j = u 0 * c^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [mul _ hj,ih (by omega),pow_succ,mul_assoc]
  have eq : window K n v 1 y = c * window K n v 0 y := (div_mul_cancel₀ _ e).symm
  rw [eq,← mul_assoc,power m le_rfl, mul 0 (by omega),mul_assoc (u 0) (c^m) c,
    ← pow_succ,h,FiniteField.pow_card]

#print axioms edge_killed

/-- At input length q, the same obstruction costs two tests per
independent shift. The second factor has length n+2 here. -/
theorem edge_response {ι E : Type*} [AddCommGroup E] [Module K E]
    {u v : ι → ℕ → K} {w : ι → E} {S : Finset ι} {b : ℕ → E}
    (h : Table m (n+1) u v w S b) (eq : m+1 = Fintype.card K) :
    outputRank K (m+(n+1)) b ≤ 2 * width m (n+1) u v S := by
  obtain ⟨Y,d,z⟩ := double_test (mats m (n+1) u v S) mats_small
  let L := window K n (residue (Fintype.card K) b) 0
  have ker : Y ≤ L.ker := by
    intro y hy
    rw [LinearMap.mem_ker]
    have a : L y = window K (n+1) b m (up y) - window K (n+1) b 1 (base y) := by
      rw [window_up,window_base,eq]
      simp only [L,window_apply,residue,Nat.zero_add,smul_sub,Finset.sum_sub_distrib]
      simp_rw [Nat.add_comm (Fintype.card K),Nat.add_comm 1]
    have q := Fintype.one_lt_card (α:=K)
    rw [a,h.response m le_rfl,h.response 1 (by omega),sub_eq_zero]
    apply sum_congr rfl
    intro i hi
    obtain ⟨p,r⟩ := z y hy _ (mem_image_of_mem (fun i => diff m (n+1) (u i) (v i)) hi)
    rw [window_up,window_base,Nat.zero_add,edge_killed _ _ y eq p r]
  have bnd := L.finrank_range_add_finrank_ker
  rw [dim_vec] at bnd
  have g := Submodule.finrank_mono ker
  unfold outputRank rk
  rw [show m+(n+1)-Fintype.card K=n by omega]
  change finrank K L.range ≤ 2 * finrank K (span K (mats m (n+1) u v S : Set (MatrixSpace K m (n+1))))
  omega

variable {r : ℕ} {u v : Fin r → ℕ → K} {w : Fin r → Vec K (m+n+1)}

theorem edge_bound (h : Formula m n u v w) (eq : m+1 = Fintype.card K) :
    m+n+1+n/2 ≤ r := by
  have c := h.cost
  cases n with
  | zero => simpa using (show _ ≤ r from le_trans (Nat.le_add_right _ _) c)
  | succ n =>
    have a := edge_response h eq
    rw [test_rank] at a
    omega

#print axioms edge_response
#print axioms edge_bound

end ShiftSpace
end
