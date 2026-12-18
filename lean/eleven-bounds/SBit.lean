import DTernary
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


abbrev F := ZMod 2
abbrev V (n : ℕ) := Vec F n
abbrev Mat (m n : ℕ) := Fin m → V n
abbrev Col := ℕ × ℕ
abbrev Plane (d e : ℕ) := V d × V e

def bit (x i : ℕ) : F := if Nat.testBit x i then 1 else 0
def read (n x : ℕ) : V n := fun i => bit x i.val
def pair (d e : ℕ) (x : Col) : Plane d e := (read d x.1,read e x.2)
def plus (x y : Col) : Col := (x.1 ^^^ y.1,x.2 ^^^ y.2)

variable {n d e m : ℕ}

@[simp] theorem bit_zero (i : ℕ) : bit 0 i = 0 := by simp [bit]
@[simp] theorem read_zero (n : ℕ) : read n 0 = 0 := funext fun _ => bit_zero _
@[simp] theorem pair_zero (d e : ℕ) : pair d e (0,0) = 0 := by simp [pair]

theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = bit x i + bit y i := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide +kernel

theorem read_xor (n x y : ℕ) : read n (x ^^^ y) = read n x + read n y :=
  funext fun _ => bit_xor _ _ _

theorem pair_plus (d e : ℕ) (x y : Col) : pair d e (plus x y) = pair d e x + pair d e y := by
  simp only [pair,plus,read_xor]; rfl

theorem bit_eq (x i : ℕ) : bit x i = 1 ↔ x.testBit i := by
  unfold bit
  cases x.testBit i <;> simp

theorem read_injective {x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (h : read n x = read n y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have g : bit x i = bit y i := congrFun h ⟨i,hi⟩
    exact Bool.eq_iff_iff.mpr (by rw [← bit_eq,← bit_eq,g])
  · rw [← Nat.mod_eq_of_lt hx,← Nat.mod_eq_of_lt hy]
    simp [Nat.testBit_mod_two_pow,hi]

theorem read_unit (j : Fin n) : read n (2^j.val) = MixedSlots.monomial n j := by
  funext i
  simp [read,bit,Nat.testBit_two_pow,MixedSlots.monomial,← Fin.ext_iff,eq_comm]

theorem read_surjective (v : V n) : ∃ i < 2^n, read n i = v := by
  let f : Fin (2^n) → V n := fun i => read n i.val
  have inj : Function.Injective f := fun i j h => Fin.ext (read_injective i.isLt j.isLt h)
  have size : Fintype.card (Fin (2^n)) = Fintype.card (V n) := by
    simp [V,Vec,F]
  obtain ⟨i,rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩).2 v
  exact ⟨i.val,i.isLt,rfl⟩

theorem dim (n : ℕ) : finrank F (V n) = n := by simp [V,Vec]

end Six
end

#print axioms Six.read_injective
#print axioms Six.read_unit
#print axioms Six.read_surjective
