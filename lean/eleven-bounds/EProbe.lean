import ECommon
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


abbrev Probe (n : ℕ) := ExactShortProducts.form 2 11 n
abbrev Right (n : ℕ) := ExactShortProducts.form 2 8 n

theorem read_apply {n : ℕ} (u : ℕ) (v : Vec F n) :
    ExactShortProducts.form 2 n u v = ∑ i : Fin n, bit u i * v i := rfl

def Check (s x a : ℕ) : Prop :=
  ∀ j : Fin 8, (∑ i : Fin 4, bit s (i.val+j.val) * bit x i) = bit a j

instance (s x a : ℕ) : Decidable (Check s x a) := by unfold Check; infer_instance

theorem read_prod {s x a : ℕ} (h : Check s x a) (y : B) :
    Probe s (prod (X x) y) = Right a y := by
  rw [read_apply,read_apply]
  simp only [prod,conv,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin 11))) (t := (univ : Finset (Fin 8)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← h j,sum_mul]
  apply sum_congr rfl
  intro i _
  let k : Fin 11 := ⟨i.val+j.val,by omega⟩
  rw [sum_eq_single k]
  · simp only [k,if_true,mul_assoc]
    rfl
  · intro l _ hl
    have hh : i.val+j.val ≠ l.val := fun e => hl (Fin.ext e.symm)
    simp [hh]
  · simp

theorem right_zero (y : B) : Right 0 y = 0 := by
  rw [read_apply]
  have hh : ∀ i : Fin 8, bit 0 i = 0 := by decide +kernel
  simp [hh]

def Image (x : ℕ) (w : C) := ∃ y, prod (X x) y = w

theorem Image.read {s x : ℕ} {w : C} (hw : Image x w) (h : Check s x 0) :
    Probe s w = 0 := by
  obtain ⟨y,rfl⟩ := hw
  rw [read_prod h, right_zero]

structure Block where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Block.Contains (D : Block) (w : C) :=
  Image D.a w ∧ Image D.b w ∧ Image D.c w ∧ Image D.d w

def Block.Both (D : Block) (p : Pair) :=
  p.At (X D.a) ∧ p.At (X D.b) ∧ p.At (X D.c) ∧ p.At (X D.d)

theorem Block.Both.columns {D : Block} {p : Pair} (h : D.Both p) :
    D.Contains p.w ∧ D.Contains p.z := by
  have aux {x : ℕ} (t : p.At (X x)) : Image x p.w ∧ Image x p.z := by
    obtain ⟨⟨y,hy,_⟩,⟨v,hv,_⟩⟩ := t
    exact ⟨⟨y,hy⟩,⟨v,hv⟩⟩
  obtain ⟨ha,hb,hc,hd⟩ := h
  exact ⟨⟨(aux ha).1,(aux hb).1,(aux hc).1,(aux hd).1⟩,
    ⟨(aux ha).2,(aux hb).2,(aux hc).2,(aux hd).2⟩⟩

end ElevenBound
end

#print axioms ElevenBound.read_prod
#print axioms ElevenBound.Block.Both.columns
