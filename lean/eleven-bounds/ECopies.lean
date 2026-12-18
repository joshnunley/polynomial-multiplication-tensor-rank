import EClash
import ERecip
import EThin
import Mathlib.Tactic.FinCases
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


def Covered (j : ℕ) (D : Block) :=
  ValidBlock D ∧ X D.a + X D.b + X D.c + X D.d = 0 ∧
  tag j (X D.a) = 0 ∧ tag j (X D.b) = 0 ∧ tag j (X D.c) = 0 ∧ tag j (X D.d) = 0

instance (j : ℕ) (D : Block) : Decidable (Covered j D) := by unfold Covered; infer_instance

def Twice (P : Program) (s : I) :=
  ∃ i j, i ≠ j ∧ (∀ x, tag s x = 0 → P.U i x = 0) ∧
    (∀ x, tag s x = 0 → P.U j x = 0)

theorem Twice.enforces {P : Program} {s : I} (e : Twice P s) {D : Block}
    (hd : Covered s D) : ∃ p, D.Both p := by
  obtain ⟨i,j,hij,hi,hj⟩ := e
  obtain ⟨⟨a,b,c,d⟩,he,ea,eb,ec,ed⟩ := hd
  have ta := P.plane hij hi hj a ea
  have tb := P.plane hij hi hj b eb
  have tc := P.plane hij hi hj c ec
  have td := P.plane hij hi hj d ed
  obtain ⟨u,v,ne,⟨au,bu,cu,du⟩,⟨av,bv,cv,dv⟩⟩ :=
    P.shared hij ta tb tc td he
      ⟨hi _ ea,hi _ eb,hi _ ec,hi _ ed⟩ ⟨hj _ ea,hj _ eb,hj _ ec,hj _ ed⟩
  exact ⟨P.pair u v,P.paired ne ta au av,P.paired ne tb bu bv,
    P.paired ne tc cu cv,P.paired ne td du dv⟩

theorem zero_tag : tag 0 = 0 := by
  apply LinearMap.ext
  intro x
  have eq : ∀ j : Fin 4, bit 0 j = 0 := by decide +kernel
  rw [tag,read_apply]
  simp [eq]

theorem Twice.only {P : Program} {s : I} (e : Twice P s) : s = 6 := by
  fin_cases s
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨4,6,12,14⟩) (by decide +kernel)
    exact False.elim (block1 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨4,6,12,14⟩) (by decide +kernel)
    exact False.elim (block1 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨1,5,9,13⟩) (by decide +kernel)
    exact False.elim (block2 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨3,7,11,15⟩) (by decide +kernel)
    exact False.elim (block3 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨8,9,10,11⟩) (by decide +kernel)
    exact False.elim (block4 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨2,7,8,13⟩) (by decide +kernel)
    exact False.elim (block5 h)
  · rfl
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨8,11,13,14⟩) (by decide +kernel)
    exact False.elim (block7 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨2,3,6,7⟩) (by decide +kernel)
    exact False.elim (block8 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨9,11,13,15⟩) (by decide +kernel)
    exact False.elim (block9 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨1,4,11,14⟩) (by decide +kernel)
    exact False.elim (block10 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨3,7,9,13⟩) (by decide +kernel)
    exact False.elim (block11 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨12,13,14,15⟩) (by decide +kernel)
    exact False.elim (block12 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨5,7,9,11⟩) (by decide +kernel)
    exact False.elim (block13 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨1,7,11,13⟩) (by decide +kernel)
    exact False.elim (block14 h)
  · obtain ⟨p,h⟩ := e.enforces (D := ⟨5,6,10,9⟩) (by decide +kernel)
    exact False.elim (block15 h)

end ElevenBound
end

#print axioms ElevenBound.Twice.enforces
#print axioms ElevenBound.Twice.only
