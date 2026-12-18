import DSlots

noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {m n q : ℕ}

variable {ι E : Type*} [AddCommGroup E] [Module K E]

/-- A partial list computes a single linear function of the product
when all its responses are constant on antidiagonals. -/
def Table (m n : ℕ) (u v : ι → ℕ → K) (w : ι → E) (S : Finset ι) (b : ℕ → E) :=
  ∀ i ≤ m, ∀ j ≤ n, b (i+j) = ∑ l ∈ S, (u l i * v l j) • w l

def residue (q : ℕ) (b : ℕ → E) : ℕ → E := fun i => b (i+q) - b (i+1)
variable {u v : ι → ℕ → K} {w : ι → E} {S : Finset ι} {b : ℕ → E}

theorem Table.flip (h : Table m n u v w S b) : Table n m v u w S b := by
  intro i hi j hj
  rw [Nat.add_comm,h _ hj _ hi]
  exact sum_congr rfl fun l _ => by rw [mul_comm]

theorem Table.response (h : Table m n u v w S b)
    (i : ℕ) (hi : i ≤ m) (y : Vec K n) :
    window K n b i y = ∑ l ∈ S, (u l i * window K n (v l) 0 y) • w l := by
  simp only [window_apply,Nat.zero_add,smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => by rw [h i hi j.val j.isLt.le,Finset.smul_sum] :
     ∀ j ∈ (univ : Finset (Fin n)), y j • b (i+j.val) =
        ∑ l ∈ S, y j • (u l i * v l j.val) • w l),sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,sum_smul]
  exact sum_congr rfl fun j _ => by rw [smul_smul,mul_left_comm]

variable [Fintype K]

theorem Table.loss (h : Table m n u v w S b) (hm : Fintype.card K ≤ m)
    (Y : Submodule K (Vec K n)) (yn : 0 < finrank K Y)
    (ann : ∀ l ∈ S, ∀ y ∈ Y, ∀ x : Vec K m, diff m n (u l) (v l) y x = 0) :
    rk (window K (m+n-Fintype.card K) (residue (Fintype.card K) b) 0) + finrank K Y ≤ n := by
  rw [show m+n-Fintype.card K = n+(m-Fintype.card K) by omega]
  apply window_bound _ _ yn
  intro i hi y hy
  have pos := Fintype.card_pos (α:=K)
  have eq : window K n (residue (Fintype.card K) b) i y =
      window K n b (i+Fintype.card K) y - window K n b (i+1) y := by
    simp only [window_apply,residue,smul_sub,Finset.sum_sub_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro j _ <;> rw [Nat.add_right_comm]
  rw [eq,h.response _ (by omega),h.response _ (by omega),← sum_sub_distrib]
  refine sum_eq_zero fun l hl => ?_
  rw [← sub_smul,← sub_mul,killed _ _ _ (ann l hl y hy) _ (by omega),zero_smul]

theorem Table.rows (h : Table m n u v w S b) (hn : Fintype.card K ≤ n)
    (Y : Submodule K (Vec K m)) (yn : 0 < finrank K Y)
    (ann : ∀ l ∈ S, ∀ x ∈ Y, ∀ y : Vec K n, diff m n (u l) (v l) y x = 0) :
    rk (window K (m+n-Fintype.card K) (residue (Fintype.card K) b) 0) + finrank K Y ≤ m := by
  rw [Nat.add_comm m n]
  apply h.flip.loss hn Y yn
  intro l hl x hx y
  have e := ann l hl x hx y
  rw [diff_apply,sub_eq_zero] at e ⊢
  rw [mul_comm,← e,mul_comm]

#print axioms Table.loss
#print axioms Table.rows

end ShiftSpace
end
