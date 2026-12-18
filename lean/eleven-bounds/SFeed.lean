import SBit
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

def Feed (e : ℕ) (A : List Col) (U : Submodule F (V d)) : Prop :=
  ∀ S : Submodule F (Plane d e),
    (∀ a ∈ A, read d a.1 ∈ U → pair d e a ∈ S) →
    ∀ x ∈ U, ∀ y, (x,y) ∈ S

def Hit (d e k : ℕ) (A : List Col) : Prop :=
  ∃ U : Submodule F (V d), finrank F U ≤ k ∧ Feed e A U

theorem Feed.pass (h : Feed e A U) (f : V d →ₗ[F] V d') (g : V e →ₗ[F] V e')
    (onto : Function.Surjective g)
    (ok : ∀ a ∈ A, ∃ b ∈ B, f (read d a.1) = read d' b.1 ∧ g (read e a.2) = read e' b.2) :
    Feed e' B (U.map f) := by
  intro S hs w hw y
  obtain ⟨x,hx,rfl⟩ := hw
  obtain ⟨z,rfl⟩ := onto y
  apply h (S.comap (f.prodMap g)) _ x hx z
  intro a ha hu
  obtain ⟨b,hb,h1,h2⟩ := ok a ha
  rw [Submodule.mem_comap,LinearMap.prodMap_apply,pair]
  change (f (read d a.1),g (read e a.2)) ∈ S
  rw [h1,h2]
  exact hs b hb ⟨_,hu,h1⟩

theorem Feed.shrink (h : Feed e A U) (dimU : finrank F U ≤ k+1)
    (f : V d →ₗ[F] V d') (g : V e →ₗ[F] V e') (onto : Function.Surjective g)
    (ok : ∀ a ∈ A, ∃ b ∈ B, f (read d a.1) = read d' b.1 ∧ g (read e a.2) = read e' b.2)
    {p : V d} (hp : p ∈ U) (ne : p ≠ 0) (drop : f p = 0) :
    Hit d' e' k B := by
  refine ⟨U.map f,?_,h.pass f g onto ok⟩
  have nz : (f.domRestrict U).ker ≠ ⊥ := by
    intro he
    have ho : (⟨p,hp⟩ : U) ∈ (f.domRestrict U).ker := drop
    rw [he,Submodule.mem_bot] at ho
    exact ne (congrArg Subtype.val ho)
  have bound := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at bound
  have q := mt Submodule.finrank_eq_zero.mp nz
  omega

theorem Feed.dimension (h : Feed e A U) (P : Finset (Plane d e))
    (hp : ∀ a ∈ A, read d a.1 ∈ U → pair d e a = 0 ∨ pair d e a ∈ P) :
    finrank F U + e ≤ P.card := by
  let S := Submodule.span F (P : Set (Plane d e))
  have full : ∀ x ∈ U, ∀ y, (x,y) ∈ S := by
    apply h
    intro a ha hu
    rcases hp a ha hu with g|g
    · rw [g]; exact S.zero_mem
    exact Submodule.subset_span g
  let f : (↥U × V e) →ₗ[F] Plane d e := U.subtype.prodMap LinearMap.id
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun t : Plane d e => t.2) eq)
  have le : f.range ≤ S := by
    rintro t ⟨⟨x,y⟩,rfl⟩
    exact full x x.property y
  have a := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj,finrank_prod,dim] at a
  apply a.trans
  simpa using finrank_span_le_card (R:=F) (P : Set (Plane d e))

end Six
end

#print axioms Six.Feed.pass
#print axioms Six.Feed.shrink
#print axioms Six.Feed.dimension
