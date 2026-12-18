import SFeed
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

def fibre (d e : ℕ) (A : List Col) (p : V d) : Finset (Plane d e) :=
  (A.toFinset.filter fun a => read d a.1 = p).image (pair d e)

def clean (d e : ℕ) (A : List Col) : Prop :=
  ∀ a ∈ A, read d a.1 = 0 → read e a.2 = 0

theorem cardSpace (U : Submodule F (V d)) : (univ : Finset U).card = 2^finrank F U := by
  have eq := Fintype.card_congr (LinearEquiv.ofFinrankEq (R:=F) (↥U) (V (finrank F U))
    (dim _).symm).toEquiv
  simpa [V,Vec,F] using eq

theorem Feed.dense (h : Feed e A U) (ok : clean d e A) {t : ℕ}
    (bound : (2^finrank F U - 1)*t < finrank F U + e) :
    ∃ p ∈ U, p ≠ 0 ∧ t < (fibre d e A p).card := by
  by_contra! bad
  let L := (univ : Finset U).erase 0
  let P := L.biUnion fun x => fibre d e A x.val
  have c : L.card = 2^finrank F U - 1 := by
    rw [show L = _ from rfl,card_erase_of_mem (mem_univ _),cardSpace]
  have size : P.card ≤ (2^finrank F U - 1)*t := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _x ∈ L, t := by
        apply sum_le_sum
        intro x hx
        exact bad x.val x.property (fun eq => (mem_erase.mp hx).1 (Subtype.ext eq))
      _ = _ := by rw [sum_const,smul_eq_mul,c]
  apply (not_lt_of_ge (le_trans (h.dimension P _) size)) bound
  intro a ha hu
  by_cases g : read d a.1 = 0
  · left
    exact Prod.ext g (ok a ha g)
  right
  exact mem_biUnion.mpr ⟨⟨_,hu⟩,mem_erase.mpr ⟨fun e => g (congrArg Subtype.val e),
    mem_univ _⟩,mem_image.mpr ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr ha,rfl⟩,rfl⟩⟩

abbrev line (p : V d) := Submodule.span F {p}

theorem Feed.one (h : Feed e A U) (ok : clean d e A) (le : finrank F U ≤ 1) (pos : 0 < e) :
    ∃ p ≠ (0 : V d), (∀ x ∈ U, x = 0 ∨ x = p) ∧ ∃ a ∈ A, read d a.1 = p := by
  obtain ⟨p,hp,ne,g⟩ := h.dense ok (t:=0) (by simp; omega)
  obtain ⟨x,hx⟩ := card_pos.mp g
  obtain ⟨a,ha,_⟩ := mem_image.mp hx
  refine ⟨p,ne,?_,a,List.mem_toFinset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have eql : line p = U :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hp)
      (by rw [line,finrank_span_singleton ne]; exact le)
  intro y hy
  rw [← eql] at hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rcases ElevenBound.bit_cases a with rfl|rfl
  · exact Or.inl (zero_smul _ _)
  exact Or.inr (one_smul _ _)

end Six
end

#print axioms Six.Feed.dense
#print axioms Six.Feed.one
