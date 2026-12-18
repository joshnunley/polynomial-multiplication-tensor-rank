import TTwo
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


def digit (s i : ℕ) : F := (ElevenProducts.digit 3 s i : F)

def word (n s : ℕ) : Vec F n := fun i => digit s i

def dot (v x : A) := ∑ i, v i * x i

theorem encode (f : L) : ∃ v, ∀ x, f x = dot v x := by
  refine ⟨fun i => f (UnitAt i),fun x => ?_⟩
  have e : (∑ i : Fin 3, x i • UnitAt i) = x := by
    funext j
    simp [UnitAt,Pi.single_apply,sum_apply]
  calc
    f x = f (∑ i : Fin 3, x i • UnitAt i) := congrArg f e.symm
    _ = _ := by simp [dot,smul_eq_mul,mul_comm]

structure FourMasks where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Inhabited

def FourMasks.entry (m : FourMasks) (i : Four) : ℕ :=
  if i = 0 then m.a else if i = 1 then m.b else if i = 2 then m.c else m.d

def FourMasks.line (m : FourMasks) : Line := fun i => word 3 (m.entry i)

def AllLines (m : FourMasks) : Prop :=
  (∀ i, m.line i ≠ 0) ∧ ∀ v : A, ∃ i : Four, dot v (m.line i) = 0

instance (m : FourMasks) : Decidable (AllLines m) := by unfold AllLines; infer_instance

def tables : List FourMasks :=
   [⟨3,9,12,21⟩,⟨1,9,10,19⟩,⟨9,16,7,25⟩,⟨9,13,4,22⟩,⟨1,3,4,7⟩,
    ⟨22,25,3,19⟩,⟨1,16,21,22⟩,⟨7,13,19,21⟩,⟨4,12,16,19⟩,⟨13,16,3,10⟩,
    ⟨1,13,12,25⟩,⟨10,22,7,12⟩,⟨10,25,4,21⟩]

abbrev K := Fin 13
def table (i : K) := tables[i.val]?.getD default

set_option maxHeartbeats 3000000

theorem covers : ∀ v : A, ∃ s : K, ∀ i, dot v ((table s).line i) = 0 := by
  decide +kernel

theorem clean : ∀ i : K, AllLines (table i) := by decide +kernel

theorem arrange (D : Circuit) : ∃ (G : Arrangement D) (s : K), G.x = (table s).line := by
  have enc (i : I) : ∃ s : K, ∀ j, D.u i ((table s).line j) = 0 := by
    obtain ⟨v,hv⟩ := encode (D.u i)
    obtain ⟨s,hs⟩ := covers v
    exact ⟨s,fun j => (hv _).trans (hs j)⟩
  choose n hn using enc
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt n (by decide)
  let s := n i
  have own (l : I) : ∃ t, D.u l ((table s).line t) = 0 := by
    obtain ⟨v,hv⟩ := encode (D.u l)
    obtain ⟨t,ht⟩ := (clean s).2 v
    exact ⟨t,(hv _).trans ht⟩
  choose owner ho using own
  have he : ∀ l ∈ ({i,j} : Finset I), ∀ k, D.u l ((table s).line k) = 0 := by
    intro l hl k
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hn _ _
    · unfold s; rw [eq]; exact hn _ _
  exact ⟨⟨_,(clean s).1,{i,j},by simp [ne],he,owner,ho⟩,s,rfl⟩

end Pencil
end

#print axioms Pencil.covers
#print axioms Pencil.clean
#print axioms Pencil.arrange
