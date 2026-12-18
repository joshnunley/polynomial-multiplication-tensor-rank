import ShortProducts
import Mathlib.Algebra.BigOperators.Fin

/-! A certificate for excluding the counting bound in binary tensor rank.
All products use arbitrary linear forms on the two inputs. -/
namespace TightImages

open Finset ShortProducts
open scoped Classical

variable {a b d r : ℕ} {K : Type*} [Field K] [Fintype K]

abbrev Problem (K : Type*) (a b d : ℕ) := Vec K a → Vec K b → Vec K d

def Computes (T : Problem K a b d)
    (U : Fin r → Form K a) (V : Fin r → Form K b) (W : Fin r → Vec K d) : Prop :=
  ∀ x y k, T x y k = ∑ i, U i x * V i y * W i k

def costs (T : Problem K a b d) : Set ℕ :=
  { r | ∃ (U : Fin r → Form K a) (V : Fin r → Form K b) (W : Fin r → Vec K d),
      Computes T U V W }

variable {T : Problem K a b d} {U : Fin r → Form K a} {V : Fin r → Form K b}
    {W : Fin r → Vec K d}

noncomputable def active (U : Fin r → Form K a) (x : Vec K a) :=
  univ.filter fun i => U i x ≠ 0

omit [Fintype K] in
theorem active_card (U : Fin r → Form K a) (x : Vec K a) :
    (active U x).card = weight U x := by
  unfold active weight nz
  rw [sum_boole]
  rfl

def coordinates (U : Fin r → Form K a) (V : Fin r → Form K b) (x : Vec K a)
    (y : Vec K b) (i : ↥(active U x)) := U i.val x * V i.val y

omit [Fintype K] in
theorem faithful (h : Computes T U V W) {x : Vec K a} (inj : Function.Injective (T x)) :
    Function.Injective (coordinates U V x) := by
  intro y z hyz
  apply inj
  funext k
  rw [h x y k, h x z k]
  apply sum_congr rfl
  intro i _
  by_cases hi : U i x = 0
  · simp [hi]
  have e : U i x * V i y = U i x * V i z :=
    congrFun hyz ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  rw [e]

theorem demand (h : Computes T U V W) {x : Vec K a} (inj : Function.Injective (T x)) :
    b ≤ weight U x := by
  have hc := Fintype.card_le_of_injective _ (faithful h inj)
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, active_card] at hc
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card : 1 < Fintype.card K)).mp hc

theorem output (h : Computes T U V W) {x : Vec K a} (inj : Function.Injective (T x))
    (tight : weight U x = b) (i : Fin r) (hi : U i x ≠ 0) :
    ∃ y, y ≠ 0 ∧ T x y = W i := by
  have card : Fintype.card (Vec K b) = Fintype.card (↥(active U x) → K) := by
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, active_card, tight]
  have surj : Function.Surjective (coordinates U V x) :=
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨faithful h inj, card⟩).2
  obtain ⟨y, eq⟩ := surj (fun j => if j.val = i then 1 else 0)
  have coeff (j : Fin r) : U j x * V j y = if j = i then 1 else 0 := by
    by_cases hj : U j x = 0
    · have ne : j ≠ i := fun e => hi (e ▸ hj)
      simp [hj, ne]
    exact congrFun eq ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  refine ⟨y, ?_, ?_⟩
  · intro e
    simpa [e] using coeff i
  · funext k
    rw [h]
    simp_rw [coeff]
    simp

theorem saturated (h : Computes T U V W) (inj : ∀ x, x ≠ 0 → Function.Injective (T x))
    (budget : r * (Fintype.card K ^ a * (Fintype.card K - 1)) ≤
       Fintype.card K * ((Fintype.card K ^ a - 1) * b)) {x : Vec K a} (hx : x ≠ 0) :
    weight U x = b := by
  have lo (v : Vec K a) : nz v * b ≤ weight U v := by
    by_cases hv : v = 0
    · simp [nz, hv]
    · simpa [nz, hv] using demand h (inj v hv)
  apply le_antisymm _ (demand h (inj x hx))
  by_contra! gt
  have lt : ∑ v : Vec K a, nz v * b < ∑ v, weight U v := by
    apply sum_lt_sum (fun v _ => lo v)
    exact ⟨x, mem_univ x, by simpa [nz, hx] using gt⟩
  rw [← sum_mul, nz_mass] at lt
  have bad := (Nat.mul_lt_mul_of_pos_left lt (Fintype.card_pos (α := K))).trans_le (all_weights U)
  simp only [Vec, Fintype.card_fun, Fintype.card_fin] at bad
  exact (not_lt_of_ge budget) bad


abbrev F := ZMod 2

/-- A parity check for a single binary form on a parallelogram. -/
theorem four_bits : ∀ (a b c d : F), a + b + c + d = 0 →
    a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 → nz a + nz b + nz c + nz d ≤ 2 := by
  intro a b c d eq zero
  have even : 2 ∣ nz a + nz b + nz c + nz d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, binary_nz, eq]
  have le (u : F) : nz u ≤ 1 := by unfold nz; split <;> decide
  have ha := le a
  have hb := le b
  have hc := le c
  have hd := le d
  have z : nz (0 : F) = 0 := by simp [nz]
  rcases zero with eq | eq | eq | eq <;> subst_vars <;> omega

theorem common_slot (u : Fin r → Form F a) (x y z t : Vec F a)
    (aff : x + y + z + t = 0)
    (exp : 2*r < weight u x + weight u y + weight u z + weight u t) :
    ∃ i, u i x ≠ 0 ∧ u i y ≠ 0 ∧ u i z ≠ 0 ∧ u i t ≠ 0 := by
  by_contra h
  have bound (i : Fin r) :
      nz (u i x) + nz (u i y) + nz (u i z) + nz (u i t) ≤ 2 := by
    apply four_bits
    · simp only [← map_add, aff, map_zero]
    · by_cases hx : u i x = 0
      · exact Or.inl hx
      by_cases hy : u i y = 0
      · exact Or.inr (Or.inl hy)
      by_cases hz : u i z = 0
      · exact Or.inr (Or.inr (Or.inl hz))
      exact Or.inr (Or.inr (Or.inr (by_contra fun ht => h ⟨i, hx, hy, hz, ht⟩)))
  have total := sum_le_sum (s := univ) fun i _ => bound i
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  unfold weight at exp
  omega

def Apart (T : Problem F a b d) (x y z t : Vec F a) : Prop :=
  ∀ (u v w j : Vec F b), T x u = T y v → T x u = T z w → T x u = T t j → u = 0

/-- A local obstruction. Other contractions need not be tight. -/
theorem forbid {A : Problem F a b d} {u : Fin r → Form F a} {v : Fin r → Form F b}
    {w : Fin r → Vec F d} (h : Computes A u v w) (x y z t : Vec F a)
    (aff : x + y + z + t = 0) (empty : Apart A x y z t)
    (hx : Function.Injective (A x)) (hy : Function.Injective (A y))
    (hz : Function.Injective (A z)) (ht : Function.Injective (A t))
    (wx : weight u x = b) (wy : weight u y = b) (wz : weight u z = b)
    (wt : weight u t = b) : 2*b ≤ r := by
  by_contra! lt
  obtain ⟨i,xi,yi,zi,ti⟩ := common_slot u x y z t aff (by omega)
  obtain ⟨x',ne,ex⟩ := output h hx wx i xi
  obtain ⟨y',_,ey⟩ := output h hy wy i yi
  obtain ⟨z',_,ez⟩ := output h hz wz i zi
  obtain ⟨t',_,et⟩ := output h ht wt i ti
  exact ne (empty x' y' z' t' (ex.trans ey.symm) (ex.trans ez.symm) (ex.trans et.symm))

theorem exclude {A : Problem F a b d} (inj : ∀ x, x ≠ 0 → Function.Injective (A x))
    (x y z t : Vec F a) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (aff : x + y + z + t = 0) (empty : Apart A x y z t)
    (budget : r * 2^a ≤ 2 * ((2^a - 1) * b)) (lt : r < 2*b) : r ∉ costs A := by
  rintro ⟨u,v,w,h⟩
  have tight {s} (hs : s ≠ 0) : weight u s = b :=
    saturated h inj (by simpa [F, ZMod.card] using budget) hs
  exact (not_le.mpr lt) (forbid h x y z t aff empty (inj x hx) (inj y hy) (inj z hz)
    (inj t ht) (tight hx) (tight hy) (tight hz) (tight ht))

#print axioms output
#print axioms forbid
#print axioms exclude

end TightImages
