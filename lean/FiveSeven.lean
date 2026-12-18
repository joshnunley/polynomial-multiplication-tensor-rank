import HyperplaneLift

/-! Exact reduction of the binary 5-by-7 product to three extension
questions. No negative computational result is assumed here. -/

namespace FiveSeven

open ShortProducts TightImages TightTables MixedSlots HyperplaneLift Finset

variable {a r : ℕ}

def column (rev : Bool) (n : ℕ) (i : Fin n) : Vec F n :=
  fun j => if rev then (if i.val+j.val+1 = n then 1 else 0)
           else (if j.val &&& i.val = j.val then 1 else 0)

def act (rev : Bool) (f : Form F a) : Form F a where
  toFun x := ∑ i, f (column rev a i) * x i
  map_add' := by intro x y; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply, mul_sum, RingHom.id_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def degree (i : Fin 5) (j : Fin 7) : Fin 11 := ⟨i.val+j.val, by omega⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem changed : ∀ (s : Bool) (i : Fin 5) (j : Fin 7) (l : Fin 11),
    conv (column s 5 i) (column s 7 j) l = column s 11 (degree i j) l := by
  unfold conv
  decide +kernel

theorem involution : ∀ (s : Bool) (u k : Fin 11),
    (∑ l : Fin 11, column s 11 u l * column s 11 l k) = if u = k then 1 else 0 := by
  decide +kernel

def transform (s : Bool) (w : ℕ → F) (k : ℕ) : F :=
  if hk : k < 11 then ∑ l : Fin 11, w l * column s 11 l ⟨k,hk⟩ else 0

theorem coefficient (s : Bool) {U : Fin r → Form F 5} {V : Fin r → Form F 7}
    {W : Fin r → ℕ → F} (h : Scheme U V W) (i : Fin 5) (j : Fin 7) (k : Fin 11) :
    (∑ t, U t (column s 5 i) * V t (column s 7 j) * transform s (W t) k) =
      if degree i j = k then 1 else 0 := by
  unfold transform
  simp only [dif_pos k.isLt, mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (involution s (degree i j) k)
  apply sum_congr rfl
  intro l _
  rw [← changed, h _ _ _ l.isLt, sum_mul]
  simp only [mul_assoc]

theorem convert (s : Bool) {U : Fin r → Form F 5} {V : Fin r → Form F 7}
    {W : Fin r → ℕ → F} (h : Scheme U V W) :
    Scheme (fun i => act s (U i)) (fun i => act s (V i)) (fun i => transform s (W i)) := by
  intro x y k hk
  symm
  change (∑ t, (∑ i, U t (column s 5 i) * x i) *
    (∑ j, V t (column s 7 j) * y j) * transform s (W t) k) = _
  simp only [sum_mul, mul_sum]
  unfold conv
  rw [sum_comm, sum_comm (f := fun i j => if (i : Fin 5).val + (j : Fin 7).val = k then x i * y j else 0)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = (∑ t, U t (column s 5 i) * V t (column s 7 j) * transform s (W t) k) *
        x i * y j := by
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by
      rw [coefficient s h i j ⟨k,hk⟩]
      simp [degree, Fin.ext_iff, ite_mul]



noncomputable def q (c : ℕ) : Form F 5 := ExactShortProducts.form 2 5 c

theorem step (s : Bool) (c e : ℕ)
    (test : ∀ i : Fin 5, dir (vector 5 c) (column s 5 i) = vector 5 e i)
    (hit : Has 7 r (q c)) : Has 7 r (q e) := by
  obtain ⟨U,V,W,h,i,eq⟩ := hit
  refine ⟨_,_,_,convert s h,i,?_⟩
  rw [eq]
  apply LinearMap.ext
  intro x
  change ∑ i : Fin 5, dir (vector 5 c) (column s 5 i) * x i = dir (vector 5 e) x
  unfold dir at *
  simp_rw [test]

theorem representatives (c : ℕ) (hc : c ∈ candidates) (hit : Has 7 r (q c)) :
    Has 7 r (q 3) ∨ Has 7 r (q 4) ∨ Has 7 r (q 9) := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at hc
  have tr := fun {c e} (f : ∀ i : Fin 5, dir (vector 5 c) (column false 5 i) = vector 5 e i) =>
    step (r := r) false c e f
  have rev := fun {c e} (f : ∀ i : Fin 5, dir (vector 5 c) (column true 5 i) = vector 5 e i) =>
    step (r := r) true c e f
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h <;> subst c
  · exact Or.inl hit
  · exact Or.inl (tr (by decide +kernel) hit)
  · exact Or.inl (rev (by decide +kernel) hit)
  · exact Or.inr (Or.inl hit)
  · have d : Has 7 r (q 12) := rev (by decide +kernel) hit
    exact Or.inr (Or.inl (tr (by decide +kernel) d))
  · exact Or.inr (Or.inl (tr (by decide +kernel) hit))
  · exact Or.inr (Or.inr hit)
  · have d : Has 7 r (q 26) := rev (by decide +kernel) hit
    have e : Has 7 r (q 18) := tr (by decide +kernel) d
    exact Or.inr (Or.inr (rev (by decide +kernel) e))
  · exact Or.inr (Or.inr (rev (by decide +kernel) hit))
  · exact Or.inr (Or.inr (tr (by decide +kernel) hit))
  · have d : Has 7 r (q 18) := tr (by decide +kernel) hit
    exact Or.inr (Or.inr (rev (by decide +kernel) d))
  · have d : Has 7 r (q 23) := rev (by decide +kernel) hit
    exact Or.inr (Or.inr (tr (by decide +kernel) d))

#print axioms representatives


abbrev costs := ExactShortProducts.costs 2 5 7

theorem pad (r : ℕ) (h : r ∈ costs) : r+1 ∈ costs := by
  obtain ⟨U,V,W,h⟩ := h
  refine ⟨Fin.cons 0 U, Fin.cons 0 V, Fin.cons 0 W, ?_⟩
  intro x y k hk
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.zero_apply, zero_mul, zero_add]
  exact h x y k hk

theorem pad_to (r n : ℕ) (h : r ∈ costs) (le : r ≤ n) : n ∈ costs := by
  induction le with
  | refl => exact h
  | step _ ih => exact pad _ ih

theorem three_cases :
    17 ∈ costs ↔ Has 7 16 (q 3) ∨ Has 7 16 (q 4) ∨ Has 7 16 (q 9) := by
  constructor
  · rintro ⟨U,V,W,h⟩
    obtain ⟨i,c,hc,eq⟩ := slot h (by decide)
    exact representatives c hc ⟨U,V,W,h,i,LinearMap.ext eq⟩
  · rintro (⟨U,V,W,h,_⟩ | ⟨U,V,W,h,_⟩ | ⟨U,V,W,h,_⟩) <;> exact ⟨U,V,W,h⟩

def threeLifts : Prop :=
  Fits 7 16 (q 3) (vector 5 1) ∨ Fits 7 16 (q 4) (vector 5 4) ∨
    Fits 7 16 (q 9) (vector 5 1)

theorem reduce : 17 ∈ costs ↔ threeLifts := by
  rw [three_cases, exact_test (q 3) (vector 5 1) (by decide +kernel),
      exact_test (q 4) (vector 5 4) (by decide +kernel),
      exact_test (q 9) (vector 5 1) (by decide +kernel)]
  rfl

theorem boundary : IsLeast costs 18 ↔ ¬threeLifts := by
  rw [← reduce]
  constructor
  · exact fun h hn => (by decide : ¬18 ≤ 17) (h.2 hn)
  · intro no
    refine ⟨ExactShortProducts.attainable rfl ElevenProducts.upper2_5, ?_⟩
    intro r hr
    by_contra! lt
    exact no (pad_to r 17 hr (by omega))

#print axioms boundary

end FiveSeven
