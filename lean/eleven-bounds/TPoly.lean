import EFour
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


abbrev F := ZMod 3
abbrev A := Vec F 3
abbrev B := Vec F 9
abbrev O := Vec F 11
abbrev I := Fin 14
abbrev L := Form F 3
abbrev R := Form F 9
abbrev Pol := Polynomial F
abbrev Space := Submodule F Pol

def pack {n : ℕ} : Vec F n →ₗ[F] Pol where
  toFun v := ∑ i : Fin n, monomial i.val (v i)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

theorem pack_apply {n : ℕ} (v : Vec F n) :
    pack v = ∑ i : Fin n, monomial i.val (v i) := rfl

theorem pack_coeff {n : ℕ} (v : Vec F n) (j : Fin n) :
    (pack v).coeff j.val = v j := by
  rw [pack_apply,finsetSum_coeff]
  simp [coeff_monomial,← Fin.ext_iff]

theorem pack_inj {n : ℕ} : Function.Injective (pack (n:=n)) := by
  intro x y e
  funext j
  rw [← pack_coeff x j,e,pack_coeff]

theorem pack_nz {n : ℕ} {x : Vec F n} (h : x ≠ 0) : pack x ≠ 0 :=
  fun e => h (pack_inj (e.trans (map_zero pack).symm))

def product (x : A) (y : B) : O := fun k => conv x y k

theorem pack_mul (x : A) (y : B) : pack (product x y) = pack x * pack y := by
  ext n
  rw [pack_apply,pack_apply,pack_apply]
  simp only [sum_mul,mul_sum,finsetSum_coeff,monomial_mul_monomial,coeff_monomial]
  by_cases hn : n < 11
  · rw [sum_eq_single (⟨n,hn⟩ : Fin 11)]
    · unfold product conv
      rw [sum_comm]
      rw [if_pos rfl]
    · intro i _ hi
      exact if_neg (fun e => hi (Fin.ext e))
    · simp
  · have h (i : Fin 11) : i.val ≠ n := by omega
    have h' (i : Fin 3) (j : Fin 9) : i.val + j.val ≠ n := by omega
    simp [h,h']

structure Circuit where
  u : I → L
  v : I → R
  w : I → O
  law : TightImages.Computes product u v w

theorem Circuit.mul (D : Circuit) (x : A) (y : B) :
    pack x * pack y = ∑ i, (D.u i x * D.v i y) • pack (D.w i) := by
  have eq : product x y = ∑ i, (D.u i x * D.v i y) • D.w i := by
    funext j
    simpa [sum_apply] using D.law x y j
  rw [← pack_mul,eq,map_sum]
  simp

end Pencil
end

#print axioms Pencil.pack_inj
#print axioms Pencil.pack_mul
#print axioms Pencil.Circuit.mul
