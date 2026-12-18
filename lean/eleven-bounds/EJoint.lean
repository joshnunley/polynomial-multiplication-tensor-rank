import ERows
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


def smallCol (a b c : ℕ) (i : Fin 8) : C :=
  fun t => bit a t * bit i 0 + bit b t * bit i 1 + bit c t * bit i 2

theorem three_bits {D : Block} {a b c : ℕ} {r : List Row}
    (h : Bound D 0 1 2 a b c r) {w : C} (hw : D.Contains w) :
    ∃ i : Fin 8, w = smallCol a b c i := by
  have tab : ∀ s t u : F, ∃ i : Fin 8, s = bit i 0 ∧ t = bit i 1 ∧ u = bit i 2 := by
    decide +kernel
  obtain ⟨i,h0,h1,h2⟩ := tab (w 0) (w 1) (w 2)
  refine ⟨i,?_⟩
  have eq := restrict h hw
  rw [h0,h1,h2] at eq
  exact eq

def Lifts (r : Row) (D : Block) (w : C) :=
  prod (X D.a) (Y r.a) = w ∧ prod (X D.b) (Y r.b) = w ∧
  prod (X D.c) (Y r.c) = w ∧ prod (X D.d) (Y r.d) = w

instance (r : Row) (D : Block) (w : C) : Decidable (Lifts r D w) := by
  unfold Lifts; infer_instance

def ValidBlock (D : Block) := X D.a ≠ 0 ∧ X D.b ≠ 0 ∧ X D.c ≠ 0 ∧ X D.d ≠ 0
instance (D : Block) : Decidable (ValidBlock D) := by unfold ValidBlock; infer_instance

def Takes (v : R) (r : Row) (u : F) :=
  v (Y r.a) = u ∧ v (Y r.b) = u ∧ v (Y r.c) = u ∧ v (Y r.d) = u

theorem lifted {D : Block} (hd : ValidBlock D) {p : Pair} (h : D.Both p)
    {r s : Row} (hr : Lifts r D p.w) (hs : Lifts s D p.z) :
    Takes p.v r 1 ∧ Takes p.u r 0 ∧ Takes p.v s 0 ∧ Takes p.u s 1 := by
  have each {x : A} (hx : x ≠ 0) (hp : p.At x) {y z : B}
      (hy : prod x y = p.w) (hz : prod x z = p.z) :
      p.v y = 1 ∧ p.u y = 0 ∧ p.v z = 0 ∧ p.u z = 1 := by
    obtain ⟨⟨a,ha,h1,h2⟩,⟨b,hb,h3,h4⟩⟩ := hp
    rw [prod_injective hx (hy.trans ha.symm),prod_injective hx (hz.trans hb.symm)]
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨a,b,c,d⟩ := each hd.1 h.1 hr.1 hs.1
  obtain ⟨e,f,g,i⟩ := each hd.2.1 h.2.1 hr.2.1 hs.2.1
  obtain ⟨j,k,l,m⟩ := each hd.2.2.1 h.2.2.1 hr.2.2.1 hs.2.2.1
  obtain ⟨n,o,q,t⟩ := each hd.2.2.2 h.2.2.2 hr.2.2.2 hs.2.2.2
  exact ⟨⟨a,e,j,n⟩,⟨b,f,k,o⟩,⟨c,g,l,q⟩,⟨d,i,m,t⟩⟩

def mix (r : Row) (i : ℕ) : B :=
  bit i 0 • Y r.a + bit i 1 • Y r.b + bit i 2 • Y r.c + bit i 3 • Y r.d

def parity (i : ℕ) : F := bit i 0 + bit i 1 + bit i 2 + bit i 3

theorem Takes.mix_eq {v : R} {r : Row} {u : F} (h : Takes v r u) (i : ℕ) :
    v (mix r i) = parity i * u := by
  simp only [mix,parity,map_add,map_smul,h.1,h.2.1,h.2.2.1,h.2.2.2,smul_eq_mul,add_mul]

def Inconsistent (r s : Row) (i j : ℕ) :=
  mix r i = mix s j ∧ (parity i = 1 ∨ parity j = 1)

instance (r s : Row) (i j : ℕ) : Decidable (Inconsistent r s i j) := by
  unfold Inconsistent; infer_instance

def atRow (m : List Row) (i : Fin 8) : Row := m[i.val]?.getD default

def Clash (m : List Row) (l : List (ℕ × ℕ)) :=
  ∀ i j : Fin 8, let p := l[8*i.val + j.val]?.getD (0,0)
                 Inconsistent (atRow m i) (atRow m j) p.1 p.2

instance (m : List Row) (l : List (ℕ × ℕ)) : Decidable (Clash m l) := by
  unfold Clash; infer_instance

theorem exclude_joint {D : Block} {a b c : ℕ} {r : List Row}
    (m : List Row) (l : List (ℕ × ℕ)) (hd : ValidBlock D)
    (h : Bound D 0 1 2 a b c r) (hl : ∀ i, Lifts (atRow m i) D (smallCol a b c i))
    (hc : Clash m l) {p : Pair} (hp : D.Both p) : False := by
  obtain ⟨i,hi⟩ := three_bits h hp.columns.1
  obtain ⟨j,hj⟩ := three_bits h hp.columns.2
  obtain ⟨h1,h2,h3,h4⟩ := lifted hd hp (hi.symm ▸ hl i) (hj.symm ▸ hl j)
  obtain ⟨eq,bad⟩ := hc i j
  rcases bad with g|g
  · have e := congrArg p.v eq
    rw [h1.mix_eq,h3.mix_eq,g,mul_one,mul_zero] at e
    exact one_ne_zero e
  · have e := congrArg p.u eq
    rw [h2.mix_eq,h4.mix_eq,g,mul_one,mul_zero] at e
    exact zero_ne_one e

end ElevenBound
end

#print axioms ElevenBound.three_bits
#print axioms ElevenBound.lifted
#print axioms ElevenBound.exclude_joint
