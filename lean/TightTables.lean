import TightImages
import ExactShortProducts

/-! Local certificates by left inverses. The raw table uses output-first
    indexing. Natural number encodings of vectors are little-endian. -/

namespace TightTables

open ShortProducts TightImages ElevenProducts
open Finset

abbrev Table := List (List (List Nat))
abbrev Mat (d b : ℕ) := Fin d → Fin b → F

variable {a b d r : ℕ}

def bit (n i : ℕ) : F := (digit 2 n i : F)
def vector (a n : ℕ) : Vec F a := fun i => bit n i
def matrix (d b : ℕ) (l : List ℕ) : Mat d b := fun i j => bit (l[i.val]?.getD 0) j
def cell (D : Table) (k i j : ℕ) : ℕ := (((D[k]?.getD [])[i]?.getD [])[j]?.getD 0)

def row (D : Table) (x : Vec F a) : Mat d b :=
  fun k j => ∑ i : Fin a, (cell D k i j : F) * x i

def applyMat (M : Mat d b) (y : Vec F b) : Vec F d :=
  fun k => ∑ j, M k j * y j

def eval (a b d : ℕ) (D : Table) : Problem F a b d :=
  fun x y => applyMat (row D x) y

def pair (L : Mat b d) (A : Mat d b) (i j : Fin b) := ∑ k, L i k * A k j

theorem apply_pair (L : Mat b d) (A : Mat d b) (u : Vec F b) (i : Fin b) :
    applyMat L (applyMat A u) i = ∑ j, pair L A i j * u j := by
  simp only [applyMat, pair, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

def IdTest (A : Mat d b) (L : Mat b d) : Prop :=
  ∀ i j, pair L A i j = if i = j then 1 else 0

instance (A : Mat d b) (L : Mat b d) : Decidable (IdTest A L) := by
  unfold IdTest
  infer_instance

theorem left (A : Mat d b) (L : Mat b d) (test : IdTest A L) :
    Function.Injective (applyMat A) := by
  have eq (u : Vec F b) : applyMat L (applyMat A u) = u := by
    funext i
    rw [apply_pair]
    simp_rw [fun j => test i j]
    simp
  exact Function.LeftInverse.injective eq

def Separate (A B C D : Mat d b) (L M N : Mat b d) : Prop :=
  ∀ i j, pair L B i j = 0 ∧ pair M C i j = 0 ∧ pair N D i j = 0 ∧
    pair L A i j + pair M A i j + pair N A i j = if i = j then 1 else 0

instance (A B C D : Mat d b) (L M N : Mat b d) : Decidable (Separate A B C D L M N) := by
  unfold Separate
  infer_instance

theorem apart (R : Table) (x y z t : Vec F a) (L M N : Mat b d)
    (test : Separate (row R x) (row R y) (row R z) (row R t) L M N) :
    Apart (eval a b d R) x y z t := by
  intro u v w q hv hw hq
  funext i
  calc
    u i = ∑ j, (pair L (row R x) i j + pair M (row R x) i j +
          pair N (row R x) i j) * u j := by
      simp_rw [fun j => (test i j).2.2.2]
      simp
    _ = applyMat L (eval a b d R x u) i + applyMat M (eval a b d R x u) i +
          applyMat N (eval a b d R x u) i := by
      simp only [eval, apply_pair, add_mul, sum_add_distrib]
    _ = applyMat L (eval a b d R y v) i + applyMat M (eval a b d R z w) i +
          applyMat N (eval a b d R t q) i := by rw [← hv, ← hw, ← hq]
    _ = 0 := by
      simp only [eval, apply_pair]
      simp_rw [fun j => (test i j).1, fun j => (test i j).2.1,
        fun j => (test i j).2.2.1]
      simp

def Matches (a b d : ℕ) (D : Table) (xs : Formula) : Prop :=
  ∀ (i : Fin a) (j : Fin b) (k : Fin d), coeff 2 xs i j k % 2 = cell D k i j

instance (D : Table) (xs : Formula) : Decidable (Matches a b d D xs) := by
  unfold Matches
  infer_instance

theorem upper (D : Table) (xs : Formula) (test : Matches a b d D xs) :
    xs.length ∈ TightImages.costs (eval a b d D) := by
  refine ⟨fun i => ExactShortProducts.form 2 a (xs.get i).1,
    fun i => ExactShortProducts.form 2 b (xs.get i).2.1,
    fun i k => (digit 2 (xs.get i).2.2 k : F), ?_⟩
  intro x y k
  have comp (k : ℕ) : (xs.map fun w =>
      (∑ i : Fin a, (digit 2 w.1 i : F) * x i) *
      (∑ j : Fin b, (digit 2 w.2.1 j : F) * y j) *
      (digit 2 w.2.2 k : F)).sum =
      ∑ i : Fin a, ∑ j : Fin b, (coeff 2 xs i j k : F) * x i * y j := by
    clear test
    induction xs with
    | nil => simp [coeff]
    | cons w xs ih =>
      unfold coeff at ih ⊢
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_mul,
        sum_add_distrib]
      rw [ih]
      congr 1
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ac_rfl
  have eq' := comp k
  rw [ExactShortProducts.sum_terms] at eq'
  refine Eq.trans ?_ eq'.symm
  simp only [eval, applyMat, row, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← test i j k, ZMod.natCast_mod]


def Convolution (a b : ℕ) (D : Table) : Prop :=
  ∀ (i : Fin a) (j : Fin b) (k : Fin (a+b-1)), cell D k i j =
    if i.val+j.val = k.val then 1 else 0

instance (D : Table) : Decidable (Convolution a b D) := by
  unfold Convolution
  infer_instance

theorem polynomial (D : Table) (test : Convolution a b D) :
    TightImages.costs (eval a b (a+b-1) D) = ExactShortProducts.costs 2 a b := by
  have point (x : Vec F a) (y : Vec F b) (k : Fin (a+b-1)) :
      eval a b (a+b-1) D x y k = conv x y k := by
    simp only [eval, applyMat, row, sum_mul, conv]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [test i j k]
    split <;> simp
  ext r
  constructor
  · rintro ⟨U,V,W,h⟩
    refine ⟨U,V,fun i k => if h : k < a+b-1 then W i ⟨k,h⟩ else 0, ?_⟩
    intro x y k hk
    simpa only [point, dif_pos hk] using h x y ⟨k,hk⟩
  · rintro ⟨U,V,W,h⟩
    refine ⟨U,V,fun i k => W i k, ?_⟩
    intro x y k
    rw [point]
    exact h x y k k.isLt

#print axioms polynomial

end TightTables
