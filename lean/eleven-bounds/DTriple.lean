import DDimension
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]
variable {d e f : V →ₗ[F] W}

set_option maxHeartbeats 800000

theorem Frame.no_triple (p : Frame d e f) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : small (a • d + b • e + c • f)) : False := by
  let R := ↥d.range × ↥e.range × ↥f.range
  let σ : R →ₗ[F] W :=
    { toFun := fun r => r.1.val + r.2.1.val + r.2.2.val
      map_add' := fun x y => by simp [R]; abel
      map_smul' := fun a x => by simp [R,smul_add] }
  have full : Function.Surjective σ := by
    intro w
    have hmem : w ∈ (d.range ⊔ e.range ⊔ f.range : Submodule F W) := p.total.symm ▸
      (show w ∈ (⊤ : Submodule F W) by trivial)
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩),rfl⟩
  let g := a • d + b • e + c • f
  let φ : V →ₗ[F] R := (a • d.rangeRestrict).prod
    ((b • e.rangeRestrict).prod (c • f.rangeRestrict))
  have inj : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    refine p.joint x ?_ ?_ ?_
    · have t : a • d x = 0 := congrArg (fun r : R => r.1.val) hx
      exact (smul_eq_zero.mp t).resolve_left ha
    · have t : b • e x = 0 := congrArg (fun r : R => r.2.1.val) hx
      exact (smul_eq_zero.mp t).resolve_left hb
    · have t : c • f x = 0 := congrArg (fun r : R => r.2.2.val) hx
      exact (smul_eq_zero.mp t).resolve_left hc
  have le : g.ker.map φ ≤ σ.ker := by
    rintro w ⟨y,hy,rfl⟩
    exact hy
  have dim := Submodule.finrank_mono le
  rw [← (Submodule.equivMapOfInjective φ inj g.ker).finrank_eq] at dim
  have k := σ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top] at k
  change finrank F W + finrank F σ.ker = finrank F (↥d.range × ↥e.range × ↥f.range) at k
  rw [finrank_prod,finrank_prod] at k
  have h1 := p.first
  have h2 := p.second
  have h3 := p.third
  have sz := p.size
  have h4 := g.finrank_range_add_finrank_ker
  change small g at h
  unfold small at *
  omega

end Disp
end

#print axioms Disp.Frame.no_triple
