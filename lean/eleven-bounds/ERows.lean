import EProbe
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Inhabited

def Row.val (r : Row) (i : ℕ) : F := bit r.a i + bit r.b i + bit r.c i + bit r.d i

def Row.Valid (r : Row) (D : Block) :=
  Check r.a D.a 0 ∧ Check r.b D.b 0 ∧ Check r.c D.c 0 ∧ Check r.d D.d 0

instance (r : Row) (D : Block) : Decidable (r.Valid D) := by
  unfold Row.Valid; infer_instance

theorem Row.annihilates {D : Block} {w : C} (h : D.Contains w)
    {r : Row} (hr : r.Valid D) :
    (∑ i : Fin 11, r.val i * w i) = 0 := by
  simp only [Row.val,add_mul,sum_add_distrib,← read_apply]
  rw [h.1.read hr.1,h.2.1.read hr.2.1,h.2.2.1.read hr.2.2.1,h.2.2.2.read hr.2.2.2]
  simp

def small (i j k : Fin 11) (a b c : ℕ) (t : Fin 11) (s : Fin 11) : F :=
  (if t = s then 1 else 0) + (if i = s then bit a t else 0) +
    (if j = s then bit b t else 0) + (if k = s then bit c t else 0)

def Bound (D : Block) (i j k : Fin 11) (a b c : ℕ) (r : List Row) : Prop :=
  ∀ t : Fin 11, (r[t.val]?.getD default).Valid D ∧
    ∀ s : Fin 11, (r[t.val]?.getD default).val s = small i j k a b c t s

instance (D : Block) (i j k : Fin 11) (a b c : ℕ) (r : List Row) :
    Decidable (Bound D i j k a b c r) := by unfold Bound; infer_instance

theorem restrict {D : Block} {i j k : Fin 11} {a b c : ℕ} {r : List Row}
    (h : Bound D i j k a b c r) {w : C} (hw : D.Contains w) :
    w = fun t : Fin 11 => bit a t * w i + bit b t * w j + bit c t * w k := by
  funext t
  have e := Row.annihilates hw (h t).1
  simp_rw [(h t).2] at e
  simp only [small,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,
    mem_univ,if_true] at e
  apply cancel_eq
  simpa only [add_assoc] using e

theorem Pair.At.ne {p : Pair} {x : A} (h : p.At x) (hx : x ≠ 0) :
    p.w ≠ 0 ∧ p.z ≠ 0 ∧ p.w ≠ p.z := by
  obtain ⟨⟨y,hy,ey,_⟩,⟨z,hz,ez,fz⟩⟩ := h
  have zero : prod x 0 = 0 := by funext k; simp [prod,conv]
  constructor
  · intro e
    have he := prod_injective hx ((hy.trans e).trans zero.symm)
    simp [he] at ey
  constructor
  · intro e
    have he := prod_injective hx ((hz.trans e).trans zero.symm)
    simp [he] at fz
  intro e
  have he := prod_injective hx ((hy.trans e).trans hz.symm)
  rw [he,ez] at ey
  exact zero_ne_one ey

theorem thin {D : Block} {i : Fin 11} {a : ℕ} {r : List Row}
    (h : Bound D i 0 0 a 0 0 r) (hx : X D.a ≠ 0) {p : Pair} (hp : D.Both p) : False := by
  obtain ⟨hw,hz,ne⟩ := hp.1.ne hx
  have forced (w) (hh : D.Contains w) (hn : w ≠ 0) : w = Z a := by
    have he := restrict h hh
    have bit0 : ∀ t : Fin 11, bit 0 t = 0 := by decide +kernel
    simp only [bit0,zero_mul,add_zero] at he
    rcases bit_cases (w i) with e|e
    · rw [e] at he
      simp only [mul_zero] at he
      exact False.elim (hn he)
    rw [e] at he
    simp only [mul_one] at he
    exact he
  exact ne ((forced _ hp.columns.1 hw).trans (forced _ hp.columns.2 hz).symm)

end ElevenBound
end

#print axioms ElevenBound.restrict
#print axioms ElevenBound.thin
