import FiveSeven
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


abbrev A := Vec F 4
abbrev B := Vec F 8
abbrev C := Vec F 11
abbrev I := Fin 16
abbrev L := Form F 4
abbrev R := Form F 8
abbrev X (n : ℕ) := vector 4 n
abbrev Y (n : ℕ) := vector 8 n
abbrev Z (n : ℕ) := vector 11 n

def prod : Problem F 4 8 11 := fun x y k => conv x y k

def tag (u : ℕ) : L := ExactShortProducts.form 2 4 u

theorem bit_cases (a : F) : a = 0 ∨ a = 1 := by
  have h : ∀ x : F, x = 0 ∨ x = 1 := by decide +kernel
  exact h a

theorem one_of_ne {a : F} (h : a ≠ 0) : a = 1 := (bit_cases a).resolve_left h

theorem twice (a : F) : a + a = 0 := by
  have h : ∀ x : F, x+x=0 := by decide +kernel
  exact h a

theorem cancel_eq {a b : F} (h : a+b=0) : a=b :=
  add_right_cancel (h.trans (twice b).symm)

theorem tag_exists (f : L) : ∃ i : I, f = tag i := by
  have tab : ∀ v : A, ∃ i : I, v = X i := by decide +kernel
  obtain ⟨i,hi⟩ := tab (fun j => f (MixedSlots.monomial 4 j))
  refine ⟨i,LinearMap.ext fun x => ?_⟩
  rw [← MixedSlots.coordinates f x]
  change (∑ j, f (MixedSlots.monomial 4 j) * x j) = ∑ j, X i j * x j
  exact sum_congr rfl fun j _ => congrArg (· * x j) (congrFun hi j)

theorem prod_injective {x : A} (hx : x ≠ 0) : Function.Injective (prod x) := by
  intro y z e
  exact ShortProducts.injective hx fun k hk => congrFun e ⟨k,hk⟩

structure Program where
  U : I → L
  V : I → R
  W : I → C
  rule : Computes prod U V W

variable (P : Program)

def Program.Tight (x : A) := x ≠ 0 ∧ weight P.U x = 8

theorem Program.demand {x : A} (hx : x ≠ 0) : 8 ≤ weight P.U x :=
  TightImages.demand P.rule (prod_injective hx)

theorem in_active {K : Type} [Field K] {a r : ℕ} (U : Fin r → Form K a) (x : Vec K a)
    (i : Fin r) (h : U i x ≠ 0) : i ∈ active U x :=
  mem_filter.mpr ⟨mem_univ _,h⟩

theorem Program.single {x : A} (h : P.Tight x) {i : I} (hi : P.U i x ≠ 0) :
    ∃ y : B, prod x y = P.W i ∧
      ∀ j, P.U j x ≠ 0 → P.V j y = if j = i then 1 else 0 := by
  have card : Fintype.card B = Fintype.card (↥(active P.U x) → F) := by
    simp only [B, Vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, active_card, h.2]
  have surj := (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨faithful P.rule (prod_injective h.1), card⟩).2
  obtain ⟨y, hy⟩ := surj (fun j => if j.val = i then 1 else 0)
  have coeff (j : I) (hj : P.U j x ≠ 0) :
      P.U j x * P.V j y = if j = i then 1 else 0 :=
    congrFun hy ⟨j, in_active _ _ _ hj⟩
  refine ⟨y,?_,fun j hj => by simpa only [one_of_ne hj, one_mul] using coeff j hj⟩
  have allc (j : I) : P.U j x * P.V j y = if j = i then 1 else 0 := by
    by_cases hj : P.U j x = 0
    · have ne : j ≠ i := fun hji => hi (hji ▸ hj)
      simp [hj,ne]
    exact coeff j hj
  funext k
  rw [P.rule]
  simp_rw [allc]
  simp

end ElevenBound
end

#print axioms ElevenBound.tag_exists
#print axioms ElevenBound.Program.single
