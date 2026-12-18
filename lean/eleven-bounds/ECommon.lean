import EPlane
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


def Hits (f : L) (x y z t : A) := f x ≠ 0 ∧ f y ≠ 0 ∧ f z ≠ 0 ∧ f t ≠ 0

theorem Program.shared (P : Program) {i j : I} (hne : i ≠ j)
    {x y z t : A} (hx : P.Tight x) (hy : P.Tight y) (hz : P.Tight z) (ht : P.Tight t)
    (aff : x+y+z+t=0)
    (hi : P.U i x = 0 ∧ P.U i y = 0 ∧ P.U i z = 0 ∧ P.U i t = 0)
    (hj : P.U j x = 0 ∧ P.U j y = 0 ∧ P.U j z = 0 ∧ P.U j t = 0) :
    ∃ a b, a ≠ b ∧ Hits (P.U a) x y z t ∧ Hits (P.U b) x y z t := by
  let g (k : I) := nz (P.U k x) + nz (P.U k y) + nz (P.U k z) + nz (P.U k t)
  have mass : ∑ k, g k = 32 := by
    simp only [g,sum_add_distrib]
    change weight P.U x + weight P.U y + weight P.U z + weight P.U t = 32
    rw [hx.2,hy.2,hz.2,ht.2]
  have bh (k) : min (g k) 2 ≤ 2 := min_le_right _ _
  have tot := budget_two bh hne (by simp [g,nz,hi]) (by simp [g,nz,hj])
  by_contra! bad
  have uniq : ∃ a, ∀ k, Hits (P.U k) x y z t → k=a := by
    by_cases h : ∃ a, Hits (P.U a) x y z t
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun k hk => by_contra fun ne => bad k a ne hk ha⟩
    exact ⟨0,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  obtain ⟨a,ha⟩ := uniq
  have each (k) : g k ≤ min (g k) 2 + if k=a then 2 else 0 := by
    by_cases h : k=a
    · have bound (s : F) : nz s ≤ 1 := by unfold nz; split <;> decide
      have e : g k ≤ 4 := Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (bound _) (bound _)) (bound _)) (bound _)
      rw [if_pos h]
      omega
    have miss : P.U k x = 0 ∨ P.U k y = 0 ∨ P.U k z = 0 ∨ P.U k t = 0 := by
      by_contra! e
      exact h (ha k e)
    have e : g k ≤ 2 := four_bits _ _ _ _ (by rw [← map_add,← map_add,← map_add,aff,map_zero]) miss
    simp [h,e]
  have he := sum_le_sum (s := univ) (fun k _ => each k)
  rw [mass,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at he
  omega

structure Pair where
  w : C
  z : C
  v : R
  u : R

def Pair.At (p : Pair) (x : A) :=
  (∃ y, prod x y = p.w ∧ p.v y = 1 ∧ p.u y = 0) ∧
  (∃ y, prod x y = p.z ∧ p.v y = 0 ∧ p.u y = 1)

def Program.pair (P : Program) (a b : I) : Pair := ⟨P.W a,P.W b,P.V a,P.V b⟩

theorem Program.paired (P : Program) {a b : I} (ne : a ≠ b) {x : A} (h : P.Tight x)
    (ha : P.U a x ≠ 0) (hb : P.U b x ≠ 0) : (P.pair a b).At x := by
  obtain ⟨y,hy,ey⟩ := P.single h ha
  obtain ⟨z,hz,ez⟩ := P.single h hb
  exact ⟨⟨y,hy,by simpa [pair] using ey a ha,by simpa [pair,Ne.symm ne] using ey b hb⟩,
    ⟨z,hz,by simpa [pair,ne] using ez a ha,by simpa [pair] using ez b hb⟩⟩

end ElevenBound
end

#print axioms ElevenBound.Program.shared
#print axioms ElevenBound.Program.paired
