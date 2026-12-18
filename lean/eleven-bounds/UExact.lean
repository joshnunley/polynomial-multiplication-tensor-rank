import UGather
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

variable {m n c e s : ℕ}

def costs (K : Type*) [Field K] (m n : ℕ) : Set ℕ :=
  {r | ∃ (u v : Fin r → ℕ → K) (w : Fin r → Vec K (m+n+1)), Formula m n u v w}

theorem reindex {ι : Type*} [Fintype ι] {r : ℕ} (card : Fintype.card ι = r)
    (u v : ι → ℕ → K) (L : (ι → K) →ₗ[K] Vec K (m+n+1))
    (ok : ∀ i ≤ m, ∀ j ≤ n, L (fun t => u t i * v t j) = unitVec K (m+n+1) (i+j)) :
    r ∈ costs K m n := by
  classical
  let a := (Fintype.equivFinOfCardEq card).symm
  refine ⟨u ∘ a,v ∘ a,fun i => L (Pi.single (a i) 1),?_⟩
  intro i hi j hj
  let z : ι → K := fun t => u t i * v t j
  let g := fun t => z t • L (Pi.single t 1)
  have sum : (∑ t, g t) = L z := by
    unfold g
    simp_rw [← map_smul,← map_sum]
    congr 1
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  exact (ok _ hi _ hj).symm.trans (sum.symm.trans (a.sum_comp g).symm)

variable [Fintype K]

theorem Places.upper (P : Places K c)
    (count : Fintype.card K + 2*c + e = m+n+1) (flag : e ≤ 1) :
    m+n+1+c ∈ costs K m n := by
  obtain ⟨L,h⟩ := P.recover count flag
  have card : Fintype.card (Price K c e) = m+n+1+c := by
    simp [Price]
    omega
  refine reindex card (fun t i => P.form e m i t) (fun t j => P.form e n j t)
    (L.comp (P.decode e)) ?_
  intro i hi j hj
  rw [LinearMap.comp_apply,P.basis_check e i j hi hj,h _ (by omega)]

theorem interpolation (K : Type*) [Field K] [Fintype K] (m n : ℕ)
    (lo : Fintype.card K ≤ m+n) (hi : m+n ≤ (Fintype.card K)^2) :
    m+n+1+(m+n-Fintype.card K+1)/2 ∈ costs K m n := by
  let q := Fintype.card K
  let c := (m+n-q+1)/2
  let e := m+n+1-(q+2*c)
  have cap : 2*c+q ≤ q^2 := by
    have even := Nat.even_iff.mp (Nat.even_mul_succ_self (Fintype.card K))
    rw [Nat.mul_add,Nat.mul_one] at even
    rw [sq] at hi ⊢
    unfold c q
    omega
  obtain ⟨Q,inj,good⟩ := pick c cap
  exact (Places.mk Q inj good).upper (e:=e) (by unfold e c q; omega) (by unfold e c q; omega)

#print axioms Places.upper
#print axioms interpolation

end ShiftSpace
end
