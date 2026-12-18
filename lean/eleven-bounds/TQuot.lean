import TIndex
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


abbrev out (u : ℕ) := ExactShortProducts.form 3 11 u
def read (u : ℕ) (x : A) (j : Fin 9) := ∑ i : Fin 3, digit u (i.val+j.val) * x i

theorem pullback (u : ℕ) (x : A) (y : B) :
    out u (product x y) = ∑ j, read u x j * y j := by
  change (∑ k : Fin 11, digit u k * conv x y k) = _
  simp only [conv,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin 11))) (t := (univ : Finset (Fin 9)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [read,sum_mul]
  apply sum_congr rfl
  intro i _
  let k : Fin 11 := ⟨i.val+j.val,by omega⟩
  rw [sum_eq_single k]
  · simp [k,mul_assoc]
  · intro t _ ht
    have e : i.val+j.val ≠ t.val := fun he => ht (Fin.ext he.symm)
    simp [e]
  · simp

def project (u v : ℕ) : O →ₗ[F] Two :=
  LinearMap.pi fun i => if i=0 then out u else out v

def pairRead (u v : ℕ) (x : A) (j : Fin 9) : Two :=
  fun i => if i=0 then read u x j else read v x j

theorem project_product (u v : ℕ) (x : A) (y : B) :
    project u v (product x y) = ∑ j, y j • pairRead u v x j := by
  funext i
  rw [sum_apply]
  by_cases h : i=0
  · simpa only [project,LinearMap.pi_apply,if_pos h,pairRead,Pi.smul_apply,smul_eq_mul,
      mul_comm] using pullback u x y
  simpa only [project,LinearMap.pi_apply,if_neg h,pairRead,Pi.smul_apply,smul_eq_mul,
    mul_comm] using pullback v x y

def trans (m : ℕ) : Two →ₗ[F] Two :=
  LinearMap.pi fun i => digit m (2*i.val) • LinearMap.proj 0 +
    digit m (2*i.val+1) • LinearMap.proj 1

structure Cert where
  c : ℕ
  u : ℕ
  v : ℕ
  m : ℕ

def Valid (x r : A) (z : Cert) :=
  (∀ j, pairRead z.u z.v x j = 0) ∧
  (∀ j, pairRead z.u z.v (word 3 z.c) j = trans z.m (pairRead z.u z.v r j)) ∧
  (∀ y : Two, ∀ d : F, trans z.m y = d • y → y 0 = 0) ∧
  (∃ j, pairRead z.u z.v r j 0 ≠ 0)

instance (x r : A) (z : Cert) : Decidable (Valid x r z) := by unfold Valid; infer_instance

def certify {x r : A} (z : Cert) (v : Valid x r z) : Test x r where
  c := word 3 z.c
  π := project z.u z.v
  op := trans z.m
  kill y := by rw [project_product]; simp [v.1]
  move y := by
    rw [project_product,project_product,map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul,v.2.1]
  eig := v.2.2.1
  sees := by
    obtain ⟨j,hj⟩ := v.2.2.2
    refine ⟨Pi.single j 1,?_⟩
    rw [project_product,sum_eq_single j]
    · simpa using hj
    · intro i _ hi
      simp [hi]
    · simp

def Checked (i : K) (a b : Cert) :=
  Valid ((table i).line 0) ((table i).line 2) a ∧
  Valid ((table i).line 1) ((table i).line 2) b

instance (i : K) (a b : Cert) : Decidable (Checked i a b) := by unfold Checked; infer_instance

theorem cleared {D : Circuit} (G : Arrangement D) {i : K} (e : G.x = (table i).line)
    (a b : Cert) (v : Checked i a b) : False :=
  G.two_bad (certify a (by rw [e]; exact v.1)) (certify b (by rw [e]; exact v.2))

end Pencil
end

#print axioms Pencil.pullback
#print axioms Pencil.project_product
#print axioms Pencil.certify
#print axioms Pencil.cleared
