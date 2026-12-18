import EResidual
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


def Quad (m : ℕ) := m = 1755 ∨ m = 877 ∨ m = 1462

theorem quad_exists (v : C) : ∃ m : ℕ, Quad m ∧ Probe m v = 0 := by
  by_cases a : Probe 1755 v = 0
  · exact ⟨1755,Or.inl rfl,a⟩
  by_cases b : Probe 877 v = 0
  · exact ⟨877,Or.inr (.inl rfl),b⟩
  refine ⟨1462,Or.inr (.inr rfl),?_⟩
  have eq : Probe 1462 v = Probe 1755 v + Probe 877 v := by
    have hb : ∀ i : Fin 11, bit 1462 i = bit 1755 i + bit 877 i := by decide +kernel
    rw [read_apply,read_apply,read_apply]
    simp only [hb,add_mul,sum_add_distrib]
  rw [eq,one_of_ne a,one_of_ne b,twice]

theorem Quad.clean {m : ℕ} (h : Quad m) : Check m 7 0 ∧ Check m 9 0 ∧ Check m 14 0 := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem Quad.test {m : ℕ} (h : Quad m) :
    Probe m (prod (X 2) (Y 28)) = 0 ∧ Probe m (prod (X 2) (Y 56)) = 0 ∧
    (Probe m (prod (X 2) (Y 1)) = 1 ∨ Probe m (prod (X 2) (Y 2)) = 1) := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

variable {P : Program}

theorem Program.read (P : Program) (m : ℕ) (x : A) (y : B) :
    Probe m (prod x y) = ∑ i, P.U i x * P.V i y * Probe m (P.W i) := by
  have e : prod x y = ∑ i, (P.U i x * P.V i y) • P.W i := by
    funext k
    simpa [sum_apply] using P.rule x y k
  rw [e,map_sum]
  simp

theorem Fixed.remainder (h : Fixed P) {m} (hm : Quad m) (hz : Probe m (P.W 11) = 0)
    (y : B) : Probe m (prod (X 2) y) =
      dot (slots P 0 6 y) (Probe m (P.W 0)) (Probe m (P.W 6)) := by
  have hits : ∀ i : I, i ∉ ({0,6} : Finset I) → numbered i (X 2) ≠ 0 → i = 11 ∨
      numbered i (X 7) ≠ 0 ∨ numbered i (X 9) ≠ 0 ∨ numbered i (X 14) ≠ 0 := by
    decide +kernel
  rw [P.read]
  refine Eq.trans (sum_subset (s₁:=({0,6} : Finset I)) (subset_univ _) ?_).symm ?_
  · intro i _ hi
    rw [h]
    by_cases hx : numbered i (X 2) = 0
    · simp [hx]
    have z : Probe m (P.W i) = 0 := by
      rcases hits i hi hx with rfl|a|a|a
      · exact hz
      · exact (h.image i (by decide +kernel) (by decide +kernel) a).read hm.clean.1
      · exact (h.image i (by decide +kernel) (by decide +kernel) a).read hm.clean.2.1
      · exact (h.image i (by decide +kernel) (by decide +kernel) a).read hm.clean.2.2
    rw [z,mul_zero]
  have a : numbered 0 (X 2) = 1 := by decide +kernel
  have b : numbered 6 (X 2) = 1 := by decide +kernel
  simp [h 0,h 6,a,b,dot,slots]

theorem Fixed.impossible (h : Fixed P) : False := by
  obtain ⟨m,hm,hz⟩ := quad_exists (P.W 11)
  obtain ⟨a,b,c⟩ := hm.test
  have e := h.remainder hm hz
  rw [e] at a b
  obtain ⟨u,v⟩ := h.full_residual.erase a b
  simp [e,dot,u,v] at c

end ElevenBound
end

#print axioms ElevenBound.quad_exists
#print axioms ElevenBound.Fixed.remainder
#print axioms ElevenBound.Fixed.impossible
