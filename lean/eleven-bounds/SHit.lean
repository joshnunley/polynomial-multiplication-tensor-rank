import SOutput
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

variable {h : ℕ}

theorem adjust (P : Submodule F (Plane d h)) (low : ∀ y : V h, (0,y) ∈ P)
    (x : V d) (hx : x ∈ P.map (LinearMap.fst F (V d) (V h))) (y : V h) : (x,y) ∈ P := by
  obtain ⟨⟨v,w⟩,hw,rfl⟩ := hx
  exact (show (v,w) + (0,y-w) = (v,y) by simp) ▸ P.add_mem hw (low _)

theorem hit_from (P : Finset (Plane d h)) (hn : P.card ≤ h + k)
    (hP : ∀ z ∈ P, ∃ a ∈ A, z = pair d h a)
    (low : ∀ y : V h, (0,y) ∈ Submodule.span F (P : Set (Plane d h))) : Hit d h k A := by
  let L := Submodule.span F (P : Set (Plane d h))
  let M := L.map (LinearMap.fst F (V d) (V h))
  have feed : Feed h A M := by
    intro S hs x hx y
    have le : L ≤ S := by
      apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨a,ha,rfl⟩ := hP z hz
      exact hs a ha ⟨_,Submodule.subset_span hz,rfl⟩
    exact le (adjust L low x hx y)
  refine ⟨M,?_,feed⟩
  let f : (↥M × V h) →ₗ[F] Plane d h := M.subtype.prodMap LinearMap.id
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun t : Plane d h => t.2) eq)
  have le : f.range ≤ L := by
    rintro t ⟨⟨x,y⟩,rfl⟩
    exact adjust L low x x.property y
  have a := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj hi,finrank_prod,dim] at a
  have b : finrank F L ≤ P.card := by
    simpa [L] using finrank_span_le_card (R:=F) (P : Set (Plane d h))
  omega

def trim (he : e ≤ h) : V h →ₗ[F] V e where
  toFun y j := y (Fin.castLE he j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Hit.trim (z : Hit d h k A) (he : e ≤ h) : Hit d e k A := by
  obtain ⟨U,l,ok⟩ := z
  have onto : Function.Surjective (Six.trim he) := by
    intro y
    obtain ⟨i,_,rfl⟩ := read_surjective y
    exact ⟨read h i,rfl⟩
  have q := ok.pass (B:=A) (LinearMap.id (R:=F) (M:=V d)) (Six.trim he) onto
    (fun a ha => ⟨a,ha,rfl,rfl⟩)
  rw [Submodule.map_id] at q
  exact ⟨U,l,q⟩

end Six
end

#print axioms Six.hit_from
#print axioms Six.Hit.trim
