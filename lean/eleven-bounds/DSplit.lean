import DPairs
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]
variable {d e f : V →ₗ[F] W}

variable {A : I → V →ₗ[F] W}
abbrev line {X : Type} [AddCommGroup X] [Module F X] (x : X) : Submodule F X :=
  Submodule.span F {x}

def Cover (A : I → V →ₗ[F] W) (d e f : V →ₗ[F] W) : Prop :=
  ∀ i, ∃ a b c : F, A i = a • d + b • e + c • f

omit [FiniteDimensional F V] in
theorem Cover.turn (h : Cover A d e f) : Cover A e f d := by
  intro i
  obtain ⟨a,b,c,r⟩ := h i
  exact ⟨b,c,a,by rw [r,add_assoc,add_comm (a • d)]⟩

theorem Frame.pivot (p : Frame d e f) : d ∉ line e ⊔ line f := by
  intro h
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have eq : (e.ker ⊓ f.ker : Submodule F V) = ⊥ := by
    apply bot_unique
    intro z hz
    have he : e z = 0 := hz.1
    have hf : f z = 0 := hz.2
    exact p.joint z (by simp [he,hf]) he hf
  have g := p.second.meet p.third
  rw [Submodule.finrank_eq_zero.mpr eq] at g
  have w := p.wide
  omega

theorem Frame.direct (p : Frame d e f) {u v : V →ₗ[F] W} (l : u ∈ line d)
    (r : v ∈ line e ⊔ line f) (eq : u + v = 0) : u = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp l
  by_cases h : a = 0
  · rw [h,zero_smul]
  apply False.elim
  exact p.pivot (((line e ⊔ line f : Submodule F (V →ₗ[F] W)).smul_mem_iff h).mp
    ((eq_neg_of_add_eq_zero_left eq).symm ▸ Submodule.neg_mem _ r))

def Split (A : I → V →ₗ[F] W) (d e f : V →ₗ[F] W) : Prop :=
  ∀ i, A i ∈ line d ∨ A i ∈ line e ⊔ line f

theorem Frame.cut (p : Frame d e f) (h : Cover A d e f) (hs : ∀ i, small (A i))
    (u : ¬ mixed d e) (v : ¬ mixed d f) : Split A d e f := by
  intro i
  obtain ⟨a,b,c,eq⟩ := h i
  have g := hs i
  rw [eq] at g ⊢
  by_cases ha : a = 0
  · right
    rw [ha,zero_smul,zero_add]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨b,rfl⟩,
      _,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at g ⊢
    by_cases hc : c = 0
    · rw [hc,zero_smul,add_zero]
      exact Or.inl (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
    exact (v ⟨a,c,ha,hc,g⟩).elim
  by_cases hc : c = 0
  · rw [hc,zero_smul,add_zero] at g
    exact (u ⟨a,b,ha,hb,g⟩).elim
  exact (p.no_triple ha hb hc g).elim

theorem Frame.split (p : Frame d e f) (h : Cover A d e f) (hs : ∀ i, small (A i)) :
    ∃ x y z, Frame x y z ∧ Split A x y z := by
  by_cases u : mixed d e
  · exact ⟨f,d,e,p.turn.turn,p.turn.turn.cut h.turn.turn hs
      (fun t => p.only_pair u t.swap) (fun t => p.flip.only_pair u.swap t.swap)⟩
  by_cases v : mixed d f
  · exact ⟨e,f,d,p.turn,p.turn.cut h.turn hs
      (fun t => p.turn.turn.only_pair v.swap t.swap) (fun t => u t.swap)⟩
  exact ⟨d,e,f,p,p.cut h hs u v⟩

end Disp
end

#print axioms Disp.Frame.direct
#print axioms Disp.Frame.split
