import DAccount

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

/-- The column for index i is the coefficient vector of t^(i+q)-t^(i+1).
Looking at the highest surviving exponent proves independence. -/
theorem test_rank [Fintype K] (s : ℕ) :
    outputRank K s (unitVec K (s+1)) = s - Fintype.card K := by
  unfold outputRank rk
  rw [LinearMap.finrank_range_of_inj,dim_vec]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y h
  by_contra bad
  let S := Finset.univ.filter fun j => y j ≠ 0
  have ne : S.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp bad
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := S.max' ne
  have hi : y i ≠ 0 := (mem_filter.mp (S.max'_mem ne)).2
  have hn := Fintype.one_lt_card (α:=K)
  let k : Fin (s+1) := ⟨i.val+Fintype.card K,by omega⟩
  have a := congrFun h k
  rw [window_apply,Finset.sum_apply,Finset.sum_eq_single i] at a
  · simp [residue,unitVec,k,(ne_of_gt hn),hi] at a
  · intro j _ hj
    by_cases z : y j = 0
    · simp [z]
    have le : j ≤ i := S.le_max' j (mem_filter.mpr ⟨mem_univ _,z⟩)
    have lt : j.val < i.val := lt_of_le_of_ne le (fun t => hj (Fin.ext t))
    simp [residue,unitVec,k,show i.val ≠ j.val by omega,
      show i.val + Fintype.card K ≠ j.val + 1 by omega]
  · simp

variable {r : ℕ} {u v : Fin r → ℕ → K} {w : Fin r → Vec K (m+n+1)}

/-- Coefficients of the two arbitrary lists of forms are indexed by ℕ.
Only entries 0..m and 0..n are read. The equality is on all basis pairs. -/
def Formula (m n : ℕ) (u v : Fin r → ℕ → K) (w : Fin r → Vec K (m+n+1)) : Prop :=
  Table m n u v w Finset.univ (unitVec K (m+n+1))

def rowMap (w : Fin r → Vec K q) : Dual K (Vec K q) →ₗ[K] Vec K r where
  toFun l i := l (w i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Formula.independent (h : Formula m n u v w) : Function.Injective (rowMap w) := by
  intro l p e
  apply (Pi.basisFun K (Fin (m+n+1))).ext
  intro k
  let i := min k.val m
  let j := k.val - i
  have eq : i+j=k.val := by unfold i j; omega
  rw [basisFun,← eq,h i (min_le_right _ _) j (by unfold j i; omega),map_sum,map_sum]
  exact sum_congr rfl fun t _ => by
    rw [map_smul,map_smul,show l (w t) = p (w t) from congrFun e t]

def combine (m n : ℕ) (u v : Fin r → ℕ → K) : Vec K r →ₗ[K] MatrixSpace K m n where
  toFun c := ∑ i, c i • diff m n (u i) (v i)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [mul_smul,Finset.smul_sum]

theorem Formula.cost (h : Formula m n u v w) :
    m+n+1 + width m n u v univ ≤ r := by
  let A := combine m n u v
  have contains : space m n u v univ ≤ A.range := by
    apply space_le
    intro i _
    refine ⟨Pi.single i 1,?_⟩
    change ∑ t, (Pi.single i (1:K) : Vec K r) t • diff m n (u t) (v t) = _
    simp [Pi.single_apply]
  have hk : (rowMap w).range ≤ A.ker := by
    rintro _ ⟨l,rfl⟩
    exact Table.balanced h l
  have rows := Submodule.finrank_mono hk
  rw [LinearMap.finrank_range_of_inj h.independent,Subspace.dual_finrank_eq,dim_vec] at rows
  have cost := LinearMap.finrank_range_add_finrank_ker (V₂:=MatrixSpace K m n) (V:=Vec K r) (K:=K) A
  rw [dim_vec] at cost
  have count := Submodule.finrank_mono contains
  unfold width
  omega

#print axioms test_rank
#print axioms Formula.independent
#print axioms Formula.cost

variable [Fintype K]

/-- A lower bound for all full polynomial products in the indicated range,
with unrestricted input forms and unrestricted output recombination. -/
theorem shift_bound (h : Formula m n u v w)
    (hm : Fintype.card K ≤ m) (hn : Fintype.card K ≤ n) :
    m+n+1 + min ((m+n-Fintype.card K+1)/2) (max ((max m n+1)/2) ((m+n)/3+1)) ≤ r := by
  have cost := h.cost
  by_cases rich : 2 * width m n u v univ < m+n-Fintype.card K
  · have c := Table.account h hm hn (by rw [test_rank]; exact rich)
    omega
  · omega

/-- Through degree sum 3q+4, the lower bound is the cost
of the rational and quadratic interpolation formula. -/
theorem quadratic_bound (h : Formula m n u v w)
    (hm : Fintype.card K ≤ m) (hn : Fintype.card K ≤ n)
    (cap : m+n ≤ 3 * Fintype.card K + 4) :
    m+n+1 + (m+n-Fintype.card K+1)/2 ≤ r := by
  have := shift_bound h hm hn
  omega

theorem ternary_bound (h : Formula m n u v w) (field : Fintype.card K = 3)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (sz : m+n = 10) : 15 ≤ r := by
  have := shift_bound h (by omega) (by omega)
  omega

#print axioms shift_bound
#print axioms quadratic_bound
#print axioms ternary_bound

end ShiftSpace
end
