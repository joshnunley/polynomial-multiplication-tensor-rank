import UExact
import DEdge
import ShortProducts
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

variable {r : ℕ}
open ShortProducts (Form Scheme conv)

/-- The original, all-input definition of bilinear cost. -/
def allCosts (K : Type*) [Field K] (a b : ℕ) : Set ℕ :=
  {r | ∃ (U : Fin r → Form K a) (V : Fin r → Form K b)
      (w : Fin r → ℕ → K), Scheme U V w}

theorem basis_product (i j k : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    conv (unitVec K (m+1) i) (unitVec K (n+1) j) k =
    if k = i+j then 1 else 0 := by
  unfold conv
  let a : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let b : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [a,b,unitVec,eq_comm]
    · intro t _ ne
      simp [unitVec,show t.val ≠ j from fun h => ne (Fin.ext h)]
    · simp
  · intro t _ ne
    simp [unitVec,show t.val ≠ i from fun h => ne (Fin.ext h)]
  · simp

theorem coefficients (h : r ∈ allCosts K (m+1) (n+1)) : r ∈ costs K m n := by
  obtain ⟨U,V,W,g⟩ := h
  refine ⟨fun l i => U l (unitVec K (m+1) i),fun l j => V l (unitVec K (n+1) j),
    fun l k => W l k,?_⟩
  intro i hi j hj
  funext k
  have e := g (unitVec K (m+1) i) (unitVec K (n+1) j) k.val (by omega)
  rw [basis_product _ _ _ hi hj] at e
  simpa only [unitVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e

theorem realization (h : r ∈ costs K m n) : r ∈ allCosts K (m+1) (n+1) := by
  obtain ⟨u,v,w,h⟩ := h
  let W (l : Fin r) (k : ℕ) := if b : k < m+n+1 then w l ⟨k,b⟩ else 0
  refine ⟨fun l => window K (m+1) (u l) 0,fun l => window K (n+1) (v l) 0,W,?_⟩
  intro x y k hk
  have b : k < m+n+1 := by omega
  have eq (i : Fin (m+1)) (j : Fin (n+1)) :
      (if k = i.val+j.val then (1:K) else 0) =
      ∑ l, u l i * v l j * W l k := by
    have e := congrFun (h i (by omega) j (by omega)) ⟨k,b⟩
    simp only [W,dif_pos b]
    simpa only [unitVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
  simp only [conv,window_apply,Nat.zero_add,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = x i * y j * (if k = i.val+j.val then 1 else 0) := by
      by_cases g : k = i.val+j.val
      · simp [g]
      · simp [g,Ne.symm g]
    _ = _ := by rw [eq,mul_sum]; exact sum_congr rfl fun l _ => by ring

theorem costs_eq (K : Type*) [Field K] (m n : ℕ) :
    allCosts K (m+1) (n+1) = costs K m n :=
  Set.ext fun _ => ⟨coefficients,realization⟩

#print axioms costs_eq

variable [Fintype K]

/-- The shift lower bound for arbitrary input forms, including asymmetric lengths. -/
theorem full_lower (h : r ∈ allCosts K (m+1) (n+1))
    (hm : Fintype.card K ≤ m) (hn : Fintype.card K ≤ n) :
    m+n+1 + min ((m+n-Fintype.card K+1)/2) (max ((max m n+1)/2) ((m+n)/3+1)) ≤ r := by
  obtain ⟨_,_,_,w⟩ := coefficients h
  exact shift_bound w hm hn

/-- When the left length is the field size, no restriction on the
other length is needed for the lower bound. -/
theorem edge_lower (h : r ∈ allCosts K (m+1) (n+1))
    (eq : m+1 = Fintype.card K) : m+n+1+n/2 ≤ r := by
  obtain ⟨_,_,_,w⟩ := coefficients h
  exact edge_bound w eq

theorem edge_exact (K : Type*) [Field K] [Fintype K] (m n : ℕ)
    (eq : m+1 = Fintype.card K) (cap : m+n ≤ (Fintype.card K)^2) :
    IsLeast (allCosts K (m+1) (n+1)) (m+n+1+n/2) := by
  refine ⟨?_,fun _ h => edge_lower h eq⟩
  rw [costs_eq]
  by_cases p : 0 < n
  · have u := interpolation K m n (by omega) cap
    rwa [show m+n-Fintype.card K+1 = n by omega] at u
  have nz : n = 0 := by omega
  subst n
  simp only [Nat.add_zero,Nat.zero_div]
  refine ⟨fun i j => if i.val = j then 1 else 0,fun _ _ => 1,
    fun i => unitVec K (m+1) i.val,?_⟩
  intro i hi j hj
  obtain rfl : j = 0 := by omega
  rw [Finset.sum_eq_single (⟨i,by omega⟩ : Fin (m+1))]
  · simp
  · intro t _ ne
    simp [show t.val ≠ i from fun e => ne (Fin.ext e)]
  · simp

/-- Uniform form with the shorter input first, including length q. -/
theorem length_lower (h : r ∈ allCosts K (m+1) (n+1))
    (hm : Fintype.card K ≤ m+1) (hn : m ≤ n) :
    m+n+1 + min ((m+n-Fintype.card K+1)/2) (max ((n+1)/2) ((m+n)/3+1)) ≤ r := by
  by_cases p : Fintype.card K ≤ m
  · simpa only [max_eq_right hn] using full_lower h p (by omega)
  have a := edge_lower h (by omega)
  have q := Fintype.one_lt_card (α:=K)
  omega

theorem lengths_capacity (K : Type*) [Field K] [Fintype K] (m n : ℕ)
    (hm : Fintype.card K ≤ m+1) (hn : m ≤ n)
    (cap : m+n ≤ (Fintype.card K)^2)
    (price : (m+n-Fintype.card K+1)/2 ≤ max ((n+1)/2) ((m+n)/3+1)) :
    IsLeast (allCosts K (m+1) (n+1)) (m+n+1+(m+n-Fintype.card K+1)/2) := by
  have q := Fintype.one_lt_card (α:=K)
  refine ⟨?_,fun r h => ?_⟩
  · rw [costs_eq]
    exact interpolation K m n (by omega) cap
  · have a := length_lower h hm hn
    rwa [min_eq_left price] at a

theorem lengths_exact (K : Type*) [Field K] [Fintype K] (m n : ℕ)
    (field : 4 ≤ Fintype.card K) (hm : Fintype.card K ≤ m+1) (hn : m ≤ n)
    (cap : m+n ≤ 3 * Fintype.card K + 4) :
    IsLeast (allCosts K (m+1) (n+1)) (m+n+1+(m+n-Fintype.card K+1)/2) := by
  apply lengths_capacity K m n hm hn _ (by omega)
  rw [sq]
  have bound := Nat.mul_le_mul_right (Fintype.card K) field
  omega

/-- With shorter degree q the same price holds up to total degree q². -/
theorem wide_exact (K : Type*) [Field K] [Fintype K] (n : ℕ)
    (hn : Fintype.card K ≤ n) (cap : Fintype.card K + n ≤ (Fintype.card K)^2) :
    IsLeast (allCosts K (Fintype.card K+1) (n+1)) (Fintype.card K+n+1+(n+1)/2) := by
  simpa only [Nat.add_sub_cancel_left] using
    (lengths_capacity K (Fintype.card K) n (by omega) hn cap (by omega))

theorem four_examples (K : Type*) [Field K] [Fintype K] (field : Fintype.card K = 4) :
    IsLeast (allCosts K 7 7) 17 ∧ IsLeast (allCosts K 8 8) 20 ∧ IsLeast (allCosts K 9 9) 23 := by
  refine ⟨?_,?_,?_⟩
  · simpa [field] using lengths_exact K 6 6 (by omega) (by omega) le_rfl (by omega)
  · simpa [field] using lengths_exact K 7 7 (by omega) (by omega) le_rfl (by omega)
  · simpa [field] using lengths_exact K 8 8 (by omega) (by omega) le_rfl (by omega)

#print axioms full_lower
#print axioms edge_lower
#print axioms edge_exact
#print axioms length_lower
#print axioms lengths_capacity
#print axioms lengths_exact
#print axioms wide_exact
#print axioms four_examples

end ShiftSpace
end
