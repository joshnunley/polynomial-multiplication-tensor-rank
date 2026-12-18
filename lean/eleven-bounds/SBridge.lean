import EFour
import SCut

/- Relate the unrestricted bilinear model to the finite square search. -/
noncomputable section
namespace Six
open ShortProducts Finset
open scoped Classical

def universePairs : Finset Col := range 64 ×ˢ range 64

def Completion : Prop :=
  ∃ S ⊆ universePairs, S.card = 16 ∧ Covers S

def linear (u : V 6) : Form F 6 where
  toFun x := ∑ i, u i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [mul_sum, mul_left_comm]

theorem representation (h : 16 ∈ ExactShortProducts.costs 2 6 6) : Completion := by
  obtain ⟨U, V', w, hs⟩ := h
  choose a ha ea using fun i => read_surjective (fun j => U i (MixedSlots.monomial 6 j))
  choose b hb eb using fun i => read_surjective (fun j => V' i (MixedSlots.monomial 6 j))
  let f (i : Fin 16) : Col := (a i,b i)
  have sub : univ.image f ⊆ universePairs := by
    simp only [Finset.subset_iff,universePairs,mem_product,mem_range]
    intro t ht
    obtain ⟨i,_,e⟩ := mem_image.mp ht
    rw [← e]
    exact ⟨ha i,hb i⟩
  obtain ⟨S,hS,hsub,c⟩ := exists_subsuperset_card_eq sub
    (card_image_le.trans (by simp : (univ : Finset (Fin 16)).card ≤ 16))
    (by rw [universePairs,card_product,card_range]; decide)
  refine ⟨S,hsub,c,fun x => ?_⟩
  have inc : Set.range (matrix ∘ f) ⊆ matrix '' (S : Set Col) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨f i,hS (mem_image_of_mem _ (mem_univ _)),rfl⟩
  apply Submodule.span_mono inc
  apply (Submodule.mem_span_range_iff_exists_fun F).mpr
  refine ⟨fun i => ∑ k : Fin 11, bit x k.val * w i k.val, ?_⟩
  funext i j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,f,matrix,outer,ea,eb,
    sum_mul,hankel]
  rw [sum_comm]
  have hk (k : Fin 11) :
      (∑ t, bit x k.val * w t k.val * (U t (MixedSlots.monomial 6 i) *
        V' t (MixedSlots.monomial 6 j))) =
        if i.val+j.val=k.val then bit x k.val else 0 := by
    have eq := hs (MixedSlots.monomial 6 i) (MixedSlots.monomial 6 j) k.val (by omega)
    rw [show (∑ t, bit x k.val * w t k.val * (U t (MixedSlots.monomial 6 i) *
      V' t (MixedSlots.monomial 6 j))) = bit x k.val *
        ∑ t, U t (MixedSlots.monomial 6 i) * V' t (MixedSlots.monomial 6 j) * w t k.val by
          rw [mul_sum]; apply sum_congr rfl; intros; ac_rfl, ← eq]
    unfold conv
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp [MixedSlots.monomial, mul_ite]
      · intro z _ hz
        simp [MixedSlots.monomial,Ne.symm hz]
      · simp
    · intro z _ hz
      simp [MixedSlots.monomial,Ne.symm hz]
    · simp
  simp_rw [hk]
  let l : Fin 11 := ⟨i.val+j.val,by omega⟩
  change (∑ k : Fin 11, if l.val = k.val then bit x k.val else 0) = bit x l.val
  simp [Fin.val_inj]

theorem realization (h : Completion) : 16 ∈ ExactShortProducts.costs 2 6 6 := by
  obtain ⟨S,_,c,hS⟩ := h
  let e := (Finset.equivFinOfCardEq c).symm
  let f : Fin 16 → Col := fun i => e i
  have inc : matrix '' (S : Set Col) ⊆ Set.range (matrix ∘ f) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨e.symm ⟨x,hx⟩, ?_⟩
    simp [f]
  have each (k : ℕ) : ∃ z : Fin 16 → F, ∑ i, z i • matrix (f i) = hankel (2^k) :=
    (Submodule.mem_span_range_iff_exists_fun F).mp
      ((Submodule.span_mono inc) (hS (2^k)))
  choose w hw using each
  let u (t : Fin 16) := read 6 (f t).1
  let v (t : Fin 16) := read 6 (f t).2
  refine ⟨fun t => linear (u t),fun t => linear (v t),fun t k => w k t,?_⟩
  intro x y k _
  have val (i j : Fin 6) : ∑ t, w k t * (u t i * v t j) =
      if i.val+j.val=k then 1 else 0 := by
    have a := congrFun (congrFun (hw k) i) j
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,matrix,outer,u,v,hankel,
      bit,Nat.testBit_two_pow,eq_comm] using a
  change conv x y k =
    ∑ t, ((∑ i, u t i * x i) * (∑ j, v t j * y j)) * w k t
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [show (∑ t, u t i * x i * (v t j * y j) * w k t) =
    (∑ t, w k t * (u t i * v t j)) * (x i * y j) by
      rw [sum_mul]; apply sum_congr rfl; intros; ac_rfl, val]
  simp [ite_mul]

theorem square_boundary :
    IsLeast (ExactShortProducts.costs 2 6 6) 17 ↔ ¬Completion := by
  constructor
  · intro h hc
    exact (by decide : ¬17 ≤ 16) (h.2 (realization hc))
  · intro no
    refine ⟨ExactShortProducts.attainable rfl ElevenProducts.upper2_6, ?_⟩
    intro r hr
    by_contra! lt
    exact no (representation (ElevenBound.pad_to hr (by omega)))

end Six
end
#print axioms Six.representation
#print axioms Six.realization
#print axioms Six.square_boundary
