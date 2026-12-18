import DTriple
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
variable {d e f : V →ₗ[F] W}

def mixed (d e : V →ₗ[F] W) : Prop :=
  ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ small (a • d + b • e)

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem mixed.swap (h : mixed d e) : mixed e d := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  exact ⟨b,a,hb,ha,add_comm (a • d) (b • e) ▸ hg⟩

omit [FiniteDimensional F W] in
theorem Frame.overlap (p : Frame d e f) (hm : mixed d e) :
    finrank F V ≤ finrank F (d.range ⊓ e.range : Submodule F W) + 4 := by
  obtain ⟨a,b,ha,hb,hg⟩ := hm
  let g := a • d + b • e
  let S := (g.ker ⊓ f.ker : Submodule F V)
  have cancel (x : S) : a • d x.val = -(b • e x.val) :=
    eq_neg_of_add_eq_zero_left x.property.1
  have inj : Function.Injective (d.comp S.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change d x.val = 0 at hx
    have q := cancel x
    rw [hx,smul_zero,eq_comm,neg_eq_zero] at q
    exact Subtype.ext (p.joint x.val hx ((smul_eq_zero.mp q).resolve_left hb) x.property.2)
  have le : (d.comp S.subtype).range ≤ d.range ⊓ e.range := by
    rintro w ⟨x,rfl⟩
    refine ⟨⟨x.val,rfl⟩, (e.range.smul_mem_iff ha).mp ?_⟩
    change a • d x.val ∈ e.range
    rw [cancel]
    exact e.range.neg_mem (e.range.smul_mem b ⟨x.val,rfl⟩)
  have bound := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj] at bound
  exact (hg.meet p.third).trans (Nat.add_le_add_right bound 4)

omit [FiniteDimensional F W] in
theorem Frame.only_pair (p : Frame d e f) (u : mixed d e) (v : mixed d f) : False := by
  have h := p.overlap u
  have k := p.flip.turn.overlap v
  have r := d.range.finrank_sup_add_finrank_inf_eq e.range
  have t := d.range.finrank_sup_add_finrank_inf_eq f.range
  have w := (d.range ⊔ e.range : Submodule F W).finrank_sup_add_finrank_inf_eq
    (d.range ⊔ f.range)
  rw [← sup_assoc,sup_eq_left.mpr (show d.range ≤ d.range ⊔ e.range from le_sup_left),p.total,finrank_top] at w
  have l := Submodule.finrank_mono
    (show d.range ≤ (d.range ⊔ e.range) ⊓ (d.range ⊔ f.range) from le_inf le_sup_left le_sup_left)
  have s := p.size
  have sz := p.wide
  have hd := p.first
  have he := p.second
  have hf := p.third
  unfold small at *
  omega

end Disp
end

#print axioms Disp.Frame.overlap
#print axioms Disp.Frame.only_pair
