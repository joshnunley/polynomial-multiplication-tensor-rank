import TAlternative
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


abbrev F := ZMod 3
abbrev Pol := Polynomial F
abbrev I := Fin 14

variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
variable {d e f : V →ₗ[F] W}

def small (d : V →ₗ[F] W) : Prop := finrank F d.range ≤ 2

omit [FiniteDimensional F W] in
theorem small.meet (hd : small d) (he : small e) :
    finrank F V ≤ finrank F (d.ker ⊓ e.ker : Submodule F V) + 4 := by
  have h := d.ker.finrank_sup_add_finrank_inf_eq e.ker
  have k := (d.ker ⊔ e.ker : Submodule F V).finrank_le
  have a := d.finrank_range_add_finrank_ker
  have b := e.finrank_range_add_finrank_ker
  unfold small at *
  omega

structure Frame (d e f : V →ₗ[F] W) : Prop where
  first : small d
  second : small e
  third : small f
  joint : ∀ y, d y = 0 → e y = 0 → f y = 0 → y = 0
  total : d.range ⊔ e.range ⊔ f.range = ⊤
  size : finrank F V + finrank F W = 10
  wide : 5 ≤ finrank F V

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem Frame.flip (p : Frame d e f) : Frame e d f :=
  ⟨p.second,p.first,p.third,fun y a b => p.joint y b a,
   by rw [sup_comm e.range,p.total],p.size,p.wide⟩

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem Frame.turn (p : Frame d e f) : Frame e f d :=
  ⟨p.second,p.third,p.first,fun y a b c => p.joint y c a b,
   by rw [sup_comm _ d.range,← sup_assoc,p.total],p.size,p.wide⟩

omit [FiniteDimensional F W] in
theorem Frame.narrow (p : Frame d e f) : finrank F V ≤ 6 := by
  have eq : (d.ker ⊓ e.ker : Submodule F V) ⊓ f.ker = ⊥ := by
    apply bot_unique
    intro y hy
    exact p.joint y hy.1.1 hy.1.2 hy.2
  have h := (d.ker ⊓ e.ker : Submodule F V).finrank_sup_add_finrank_inf_eq f.ker
  rw [Submodule.finrank_eq_zero.mpr eq] at h
  have h1 := (d.ker ⊓ e.ker ⊔ f.ker : Submodule F V).finrank_le
  have h2 := p.first.meet p.second
  have h3 := f.finrank_range_add_finrank_ker
  have h4 := p.third
  unfold small at h4
  omega

end Disp
end

#print axioms Disp.small.meet
#print axioms Disp.Frame.narrow
