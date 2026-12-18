import TGrowth
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


theorem more_le {V U : Space} (h : V ≤ U) (g : ∀ p ∈ V, X * p ∈ U) : more V ≤ U := by
  apply sup_le h
  rintro _ ⟨z,hz,rfl⟩
  exact g z hz

theorem two_le {V U : Space} (h : ∀ p ∈ V, p ∈ U ∧ X * p ∈ U ∧ X * (X * p) ∈ U) :
    more (more V) ≤ U := by
  apply more_le (more_le (fun p hp => (h p hp).1) (fun p hp => (h p hp).2.1))
  intro z hz
  obtain ⟨p,hp,_,⟨r,hr,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [mul_add]
  exact add_mem (h p hp).2.1 (h r hr).2.2

theorem pack_three (x : A) :
    pack x = C (x 0) + C (x 1) * X + C (x 2) * X^2 := by
  rw [pack_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [← C_mul_X_pow_eq_monomial,add_assoc]

abbrev UnitAt (i : Fin 3) : A := Pi.single i 1

theorem small_growth {Y : Submodule F B} {U : Space}
    (h : ∀ x : A, ∀ y ∈ Y, pack x * pack y ∈ U) : more (more (room Y)) ≤ U := by
  apply two_le
  rintro _ ⟨y,hy,rfl⟩
  have a := h (UnitAt 0) y hy
  have b := h (UnitAt 1) y hy
  have c := h (UnitAt 2) y hy
  rw [pack_three] at a b c
  simp [UnitAt,sq,mul_assoc] at a b c
  exact ⟨a,b,c⟩

theorem constant_mem {U : Space} (a : F) {z : Pol} (hz : z ∈ U) : C a * z ∈ U := by
  rw [← Polynomial.smul_eq_C_mul]
  exact U.smul_mem a hz

theorem second {U : Space} (x : A) {p : Pol} (h : p ∈ U) :
    pack x * p ∈ more (more U) := by
  rw [pack_three,add_mul,add_mul,mul_assoc,mul_assoc,sq,mul_assoc]
  exact add_mem (add_mem (constant_mem _ (in_more (in_more h)))
    (constant_mem _ (in_more (x_more h)))) (constant_mem _ (x_more (x_more h)))

theorem first {U : Space} (x : Vec F 2) {p : Pol} (h : p ∈ U) :
    pack x * p ∈ more U := by
  have eq : pack x = C (x 0) + C (x 1) * X := by
    rw [pack_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [← C_mul_X_pow_eq_monomial]
  rw [eq,add_mul,mul_assoc]
  exact add_mem (constant_mem _ (in_more h)) (constant_mem _ (x_more h))

end Pencil
end

#print axioms Pencil.small_growth
#print axioms Pencil.second
#print axioms Pencil.first
