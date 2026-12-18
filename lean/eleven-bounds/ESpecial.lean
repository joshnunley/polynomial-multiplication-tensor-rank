import EEnds
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


variable {P : Program}
def crossBlock : Block := ⟨1,6,8,15⟩

theorem Fixed.image {x : ℕ} (h : Fixed P) (i : I) (hx : X x ≠ 0)
    (he : tag 6 (X x) = 0) (hi : numbered i (X x) ≠ 0) : Image x (P.W i) := by
  obtain ⟨y,hy,_⟩ := P.single (h.tight hx he) (i:=i) (by rw [h]; exact hi)
  exact ⟨y,hy⟩

theorem Fixed.cross {i : I} (h : Fixed P) (hi : i=11 ∨ i=13) :
    crossBlock.Contains (P.W i) := by
  rcases hi with rfl|rfl <;> unfold crossBlock Block.Contains <;>
    refine ⟨h.image _ ?_ ?_ ?_,h.image _ ?_ ?_ ?_,h.image _ ?_ ?_ ?_,h.image _ ?_ ?_ ?_⟩ <;>
    decide +kernel

def Special (y : B) := y = Y 20 ∨ y = Y 40 ∨ y = Y 60

set_option maxHeartbeats 3000000

theorem special_preimage {w : C} (h : crossBlock.Contains w) {y : B}
    (hy : prod (X 6) y = w) (hne : y ≠ 0) : Special y := by
  have res := restrict (D:=crossBlock) (i:=3) (j:=4) (k:=0)
    (a:=136) (b:=240) (c:=0) (r:=[
      ⟨0,1,0,0⟩,
      ⟨0,0,2,0⟩,
      ⟨0,0,4,0⟩,
      ⟨0,0,0,0⟩,
      ⟨0,0,0,0⟩,
      ⟨768,1,2,819⟩,
      ⟨256,1022,4,682⟩,
      ⟨256,1,0,409⟩,
      ⟨256,0,0,0⟩,
      ⟨512,0,0,0⟩,
      ⟨1024,0,0,0⟩]) (by decide +kernel) h
  have tab : ∀ a b c : F, ∃ t : B, (t = 0 ∨ Special t) ∧
      prod (X 6) t = fun i : Fin 11 => bit 136 i*a + bit 240 i*b + bit 0 i*c := by
    intro a b c
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl
    · refine ⟨0,Or.inl rfl,?_⟩
      rcases bit_cases c with rfl|rfl <;> decide +kernel
    · refine ⟨Y 40,Or.inr (.inr (.inl rfl)),?_⟩
      rcases bit_cases c with rfl|rfl <;> decide +kernel
    · refine ⟨Y 60,Or.inr (.inr (.inr rfl)),?_⟩
      rcases bit_cases c with rfl|rfl <;> decide +kernel
    · refine ⟨Y 20,Or.inr (.inl rfl),?_⟩
      rcases bit_cases c with rfl|rfl <;> decide +kernel
  obtain ⟨t,ht,e⟩ := tab (w 3) (w 4) (w 0)
  have eq := prod_injective (show X 6 ≠ 0 by decide +kernel)
    ((hy.trans res).trans e.symm)
  exact (show y = 0 ∨ Special y from eq.symm ▸ ht).resolve_left hne

end ElevenBound
end

#print axioms ElevenBound.Fixed.image
#print axioms ElevenBound.Fixed.cross
#print axioms ElevenBound.special_preimage
