import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset
open scoped Classical
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The column span and the common right kernel of a space of matrices. -/
def columns (U : Submodule K (V →ₗ[K] W)) := ⨆ A ∈ U, LinearMap.range A

def nulls (U : Submodule K (V →ₗ[K] W)) := ⨅ A ∈ U, LinearMap.ker A

def size (U : Submodule K (V →ₗ[K] W)) :=
  finrank K (columns U) + (finrank K V - finrank K (nulls U))

abbrev rk (A : V →ₗ[K] W) := finrank K (LinearMap.range A)

variable (U : Submodule K (V →ₗ[K] W)) (A B : V →ₗ[K] W)

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem mem_nulls (x : V) : x ∈ nulls U ↔ ∀ M ∈ U, M x = 0 := by
  simp only [nulls,Submodule.mem_iInf,LinearMap.mem_ker]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem ranges (h : A ∈ U) : LinearMap.range A ≤ columns U :=
  le_iSup₂ (f:=fun M (_ : M ∈ U) => LinearMap.range M) A h

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem append (B : V →ₗ[K] W) :
    columns (U ⊔ K ∙ B) = columns U ⊔ LinearMap.range B ∧
    nulls (U ⊔ K ∙ B) = nulls U ⊓ LinearMap.ker B := by
  constructor
  · refine le_antisymm (iSup₂_le fun M h x hx => ?_) (sup_le ?_ ?_)
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp h
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
      obtain ⟨y,rfl⟩ := hx
      rw [add_apply,smul_apply,← map_smul]
      exact add_mem (mem_sup_left (ranges U a ha (mem_range_self _ _)))
        (mem_sup_right (mem_range_self _ _))
    · exact iSup₂_le fun M h => ranges _ _ (mem_sup_left h)
    · exact ranges _ _ (mem_sup_right (mem_span_singleton_self B))
  · ext x
    simp only [mem_nulls,Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · exact fun h => ⟨fun M g => h M (mem_sup_left g),h B (mem_sup_right
        (mem_span_singleton_self B))⟩
    · rintro ⟨h,e⟩ M hM
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hM
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
      rw [add_apply,smul_apply,e,smul_zero,add_zero,h a ha]

omit [FiniteDimensional K W] in
/-- The kernel of A+B maps by A into the common column space.
Its kernel there is the common kernel. -/
theorem defect :
    finrank K (LinearMap.ker (A+B)) ≤
      finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) +
      finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) := by
  let D := LinearMap.ker (A+B)
  let f := A.domRestrict D
  have r : LinearMap.range f ≤ LinearMap.range A ⊓ LinearMap.range B := by
    rintro _ ⟨x,rfl⟩
    have eq : A x + B x = 0 := x.property
    exact ⟨⟨x,rfl⟩,⟨-x,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left eq).symm⟩⟩
  have s : Submodule.map D.subtype f.ker ≤ A.ker ⊓ B.ker := by
    rintro _ ⟨x,h,rfl⟩
    have a : A x = 0 := h
    have eq : A x + B x = 0 := x.property
    exact ⟨a,by rw [a,zero_add] at eq; exact eq⟩
  have g := (Submodule.equivMapOfInjective D.subtype D.subtype_injective f.ker).finrank_eq
  exact f.finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add (finrank_mono r) (g.le.trans (finrank_mono s)))

/-- Adding B can enlarge the two spaces only by the rank of B plus
the change in rank from A to A+B, for any current matrix A. -/
theorem increment (h : A ∈ U) :
    size (U ⊔ K ∙ B) + rk A ≤ size U + rk B + rk (A+B) := by
  obtain ⟨c,k⟩ := append U B
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (columns U) B.range
  have hk := Submodule.finrank_sup_add_finrank_inf_eq (nulls U) B.ker
  have le : nulls U ≤ A.ker := fun x hx => (mem_nulls U x).mp hx A h
  have a := Submodule.finrank_mono (sup_le_sup_right le B.ker)
  have b := Submodule.finrank_mono (inf_le_inf_right B.range (ranges U A h))
  have m := Submodule.finrank_sup_add_finrank_inf_eq A.ker B.ker
  have n := defect A B
  have l := A.finrank_range_add_finrank_ker
  have p := B.finrank_range_add_finrank_ker
  have q := (A+B).finrank_range_add_finrank_ker
  have := (nulls U ⊓ B.ker : Submodule K V).finrank_le
  unfold size rk
  rw [c,k]
  omega

omit [FiniteDimensional K W] in
theorem singleton (A : V →ₗ[K] W) : size (K ∙ A) = 2 * rk A := by
  have a : columns (⊥ : Submodule K (V →ₗ[K] W)) = ⊥ := by simp [columns]
  have b : nulls (⊥ : Submodule K (V →ₗ[K] W)) = ⊤ := by simp [nulls]
  obtain ⟨c,k⟩ := append (⊥ : Submodule K (V →ₗ[K] W)) A
  rw [bot_sup_eq,a,bot_sup_eq] at c
  rw [bot_sup_eq,b,top_inf_eq] at k
  unfold size rk
  rw [c,k]
  have := A.finrank_range_add_finrank_ker
  omega
#print axioms increment
#print axioms singleton

end ShiftSpace
end
