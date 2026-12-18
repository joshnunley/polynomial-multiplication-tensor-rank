import TPoly
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


def shift : Pol →ₗ[F] Pol := LinearMap.mulLeft F X
def more (V : Space) := V ⊔ V.map shift

instance (V : Space) [FiniteDimensional F V] : FiniteDimensional F (more V) := by
  unfold more
  infer_instance

theorem in_more {V : Space} {z : Pol} (h : z ∈ V) : z ∈ more V :=
  Submodule.mem_sup_left h

theorem x_more {V : Space} {z : Pol} (h : z ∈ V) : X * z ∈ more V :=
  Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨z,h,rfl⟩)

theorem growth (V : Space) [FiniteDimensional F V] :
    finrank F (more (more V)) + finrank F V ≤ 2 * finrank F (more V) := by
  have inj : Function.Injective shift := fun _ _ h => mul_left_cancel₀ X_ne_zero h
  have cnt (U : Space) : finrank F U = finrank F (U.map shift) :=
    (Submodule.equivMapOfInjective shift inj U).finrank_eq
  have lo : V.map shift ≤ more V ⊓ (more V).map shift :=
    le_inf le_sup_right (Submodule.map_mono (show V ≤ more V from le_sup_left))
  have rank := Submodule.finrank_mono lo
  have eq : finrank F (more (more V)) + finrank F ↥(more V ⊓ (more V).map shift) =
      finrank F (more V) + finrank F ((more V).map shift) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [← cnt] at rank
  rw [← cnt (more V)] at eq
  omega

theorem seventh (V : Space) [FiniteDimensional F V]
    (small : 3 ≤ finrank F V) (large : 9 ≤ finrank F (more (more (more (more V))))) :
    7 ≤ finrank F (more (more V)) := by
  have h1 := growth V
  have h2 := growth (more V)
  have h3 := growth (more (more V))
  omega

def room (Y : Submodule F B) : Space := Y.map pack

instance (Y : Submodule F B) : FiniteDimensional F (room Y) := by
  unfold room
  infer_instance

theorem room_dim (Y : Submodule F B) : finrank F (room Y) = finrank F Y :=
  (Submodule.equivMapOfInjective pack pack_inj Y).finrank_eq.symm

theorem room_in {Y : Submodule F B} {y : B} (h : y ∈ Y) : pack y ∈ room Y :=
  Submodule.mem_map.mpr ⟨y,h,rfl⟩

theorem lower_nine {V : Space} [FiniteDimensional F V] {p : Pol} (hn : p ≠ 0)
    (h : ∀ y : B, p * pack y ∈ V) : 9 ≤ finrank F V := by
  let f : B →ₗ[F] Pol := (LinearMap.mulLeft F p).comp pack
  have inj : Function.Injective f := fun _ _ e => pack_inj (mul_left_cancel₀ hn e)
  have inc : f.range ≤ V := by
    rintro _ ⟨y,rfl⟩
    exact h y
  have d := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj] at d
  simpa [B,Vec] using d

end Pencil
end

#print axioms Pencil.growth
#print axioms Pencil.seventh
#print axioms Pencil.lower_nine
