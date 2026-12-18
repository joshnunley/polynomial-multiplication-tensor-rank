import EEdge
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


variable {P : Program}

def Strip (x e : ℕ) (s : Finset I) :=
  ∀ i, i ∈ s ↔ numbered i (X x) ≠ 0 ∧ numbered i (X e) = 0

instance (x e : ℕ) (s : Finset I) : Decidable (Strip x e s) := by
  unfold Strip; infer_instance

theorem Fixed.strip (h : Fixed P) {x e : ℕ} {s : Finset I}
    (he : X e ≠ 0) (ha : tag 6 (X e) = 0) (test : Strip x e s)
    (k : Fin 11) (hk : Check (2^k.val) e 0) (y : B) :
    prod (X x) y k = ∑ i ∈ s, P.V i y * P.W i k := by
  rw [P.rule]
  refine Eq.trans (sum_subset (s₁:=s) (subset_univ _) ?_).symm ?_
  · intro i _ hi
    rw [h]
    by_cases hx : numbered i (X x) = 0
    · simp [hx]
    have hn : numbered i (X e) ≠ 0 := fun hh => hi ((test i).mpr ⟨hx,hh⟩)
    have hz := (h.image i he ha hn).read hk
    rw [one_read] at hz
    rw [hz,mul_zero]
  exact sum_congr rfl fun i hi => by rw [h,one_of_ne ((test i).mp hi).1,one_mul]

def term (P : Program) (i : I) (j : Fin 11) (y : B) := P.V i y * P.W i j

def rem (P : Program) (k : Fin 11) (y : B) :=
  term P 0 k y + term P 6 k y

def Tin (k : Fin 11) := k = 1 ∨ k = 2
def Top (k : Fin 11) := k = 9 ∨ k = 8

theorem low_check {k} (h : Tin k) : Check (2^k.val) 8 0 := by
  rcases h with rfl|rfl <;> decide +kernel

theorem high_check {k} (h : Top k) : Check (2^k.val) 1 0 := by
  rcases h with rfl|rfl <;> decide +kernel

end ElevenBound
end

#print axioms ElevenBound.Fixed.strip
#print axioms ElevenBound.low_check
#print axioms ElevenBound.high_check
