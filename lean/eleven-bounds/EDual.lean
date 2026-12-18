import ETwo

/-! Read the two exceptional slots using only x=3 and x=12, then
isolate slot 13 in the right dual basis at the tight left input 15. -/
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical
variable {P : Program}

set_option maxHeartbeats 1400000

/-- On the two preimages at x=6, the endpoint strips read the residual. -/
theorem Fixed.strips (h : Fixed P) {y : B} (hy : y = Y 20 ∨ y = Y 40) :
    (∀ k, Tin k → rem P k y = prod (X 3) y k) ∧
    (∀ k, Top k → rem P k y = prod (X 12) y k) := by
  have zero (j : I) (hj : Edge j) : P.V j y = 0 := by
    rcases hy with rfl|rfl
    · exact (h.edge j hj).1
    · exact (h.edge j hj).2
  constructor
  · intro k hk
    have a : P.V 1 y = 0 := by rw [h.low]; rcases hy with rfl|rfl <;> decide +kernel
    rw [h.strip (e:=8) (s:={0,6,1,2,5}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k (low_check hk)]
    simp [rem,term,a,zero 2 (by decide +kernel),zero 5 (by decide +kernel)]
  · intro k hk
    have a : P.V 8 y = 0 := by rw [h.high]; rcases hy with rfl|rfl <;> decide +kernel
    rw [h.strip (e:=1) (s:={0,6,8,4,10}) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k (high_check hk)]
    simp [rem,term,a,zero 4 (by decide +kernel),zero 10 (by decide +kernel)]

/-- Rows 1 and 9 vanish. Rows 2 and 8 detect both slots. -/
theorem Fixed.pivot (h : Fixed P) :
    (∀ y, rem P 1 y = 0 ∧ rem P 9 y = 0) ∧
    ∀ y, rem P 2 y = 0 → rem P 8 y = 0 → P.V 0 y = 0 ∧ P.V 6 y = 0 := by
  obtain ⟨a,b⟩ := h.strips (y:=Y 20) (.inl rfl)
  obtain ⟨c,d⟩ := h.strips (y:=Y 40) (.inr rfl)
  have u : rem P 2 (Y 20) = 1 := (a 2 (.inr rfl)).trans (by decide +kernel)
  have v : rem P 2 (Y 40) = 0 := (c 2 (.inr rfl)).trans (by decide +kernel)
  have w : rem P 8 (Y 20) = 0 := (b 8 (.inr rfl)).trans (by decide +kernel)
  have z : rem P 8 (Y 40) = 1 := (d 8 (.inr rfl)).trans (by decide +kernel)
  have base : Full (slots P 0 6 (Y 20)) (slots P 0 6 (Y 40)) :=
    full (a:=P.W 0 2) (b:=P.W 6 2) (c:=P.W 0 8) (d:=P.W 6 8) u v w z
  have rows : Full (P.W 0 2,P.W 6 2) (P.W 0 8,P.W 6 8) :=
    Full.rows (s:=slots P 0 6 (Y 20)) (t:=slots P 0 6 (Y 40)) u v w z
  constructor
  · obtain ⟨e,f⟩ := base.erase (a:=P.W 0 1) (b:=P.W 6 1)
      ((a 1 (.inl rfl)).trans (by decide +kernel)) ((c 1 (.inl rfl)).trans (by decide +kernel))
    obtain ⟨i,j⟩ := base.erase (a:=P.W 0 9) (b:=P.W 6 9)
      ((b 9 (.inl rfl)).trans (by decide +kernel)) ((d 9 (.inl rfl)).trans (by decide +kernel))
    simp [rem,term,e,f,i,j]
  · intro y m n
    have p := rows.kernel (s:=slots P 0 6 y) m n
    exact ⟨congrArg Prod.fst p,congrArg Prod.snd p⟩


/-- The three dual coordinates we need, all at input 15. -/
theorem Fixed.dual15 (h : Fixed P) (i : I) (hi : numbered i (X 15) ≠ 0) :
    ∃ y, prod (X 15) y = P.W i ∧
      ∀ j, numbered j (X 15) ≠ 0 → P.V j y = if j=i then 1 else 0 := by
  obtain ⟨y,e,f⟩ := P.single (h.tight (x:=15) (by decide +kernel) (by decide +kernel))
    (i:=i) (by rw [h]; exact hi)
  exact ⟨y,e,fun j hj => f j (by rw [h]; exact hj)⟩

theorem Fixed.isolated (h : Fixed P) (y : B) (a : P.V 2 y = 0) (b : P.V 7 y = 0)
    {k} (hk : Tin k) : prod (X 2) y k = rem P k y + term P 3 k y := by
  rw [h.strip (e:=8) (s:={0,6,2,7,3}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (low_check hk)]
  simp [rem,term,a,b,add_assoc]

theorem Fixed.reflected (h : Fixed P) (y : B) (a : P.V 4 y = 0) (b : P.V 14 y = 0)
    {k} (hk : Top k) : prod (X 4) y k = rem P k y + term P 12 k y := by
  rw [h.strip (e:=1) (s:={0,6,4,14,12}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (high_check hk)]
  simp [rem,term,a,b,add_assoc]

theorem Fixed.dual_units (h : Fixed P) : P.W 3 1 = 1 ∧ P.W 12 9 = 1 := by
  constructor
  · obtain ⟨y,_,f⟩ := h.dual15 1 (by decide +kernel)
    have one : P.V 1 y = 1 := f 1 (by decide +kernel)
    have e := h.isolated y (f 2 (by decide +kernel)) (f 7 (by decide +kernel)) (k:=1) (.inl rfl)
    rw [scalar (m:=1) (by decide +kernel),← h.low,one,(h.pivot.1 y).1] at e
    exact one_of_ne (by intro no; simp [term,no] at e)
  · obtain ⟨y,_,f⟩ := h.dual15 8 (by decide +kernel)
    have one : P.V 8 y = 1 := f 8 (by decide +kernel)
    have e := h.reflected y (f 4 (by decide +kernel)) (f 14 (by decide +kernel)) (k:=9) (.inl rfl)
    rw [scalar (m:=128) (by decide +kernel),← h.high,one,(h.pivot.1 y).2] at e
    exact one_of_ne (by intro no; simp [term,no] at e)

theorem Fixed.short_dual (h : Fixed P) {z : B} (e : prod (X 15) z = P.W 13) :
    z = Y 8 ∨ z = Y 16 ∨ z = Y 24 := by
  obtain ⟨y,g,v⟩ := P.single (h.tight (x:=6) (by decide +kernel) (by decide +kernel))
    (i:=13) (by rw [h]; decide +kernel)
  have one : P.V 13 y = 1 := v 13 (by rw [h]; decide +kernel)
  have s := special_preimage (h.cross (.inr rfl)) g (by intro no; simp [no] at one)
  have inj := prod_injective (show X 15 ≠ 0 by decide +kernel)
  have eq := e.trans g.symm
  rcases s with rfl|rfl|rfl
  · exact .inl (inj (eq.trans (by decide +kernel)))
  · exact .inr (.inl (inj (eq.trans (by decide +kernel))))
  · exact .inr (.inr (inj (eq.trans (by decide +kernel))))


/-- The dual vector of slot 13 leaves slots 10 and 15. Both are
active at input 7, whereas t z is nonzero modulo 1+t+t². -/
theorem Fixed.dual_contradiction (h : Fixed P) : False := by
  obtain ⟨z,ez,f⟩ := h.dual15 13 (by decide +kernel)
  have short := h.short_dual ez
  have lo {k} (hk : Tin k) := h.isolated z (f 2 (by decide +kernel)) (f 7 (by decide +kernel)) hk
  have hi {k} (hk : Top k) := h.reflected z (f 4 (by decide +kernel)) (f 14 (by decide +kernel)) hk
  have zero : prod (X 2) z 1 = 0 ∧ prod (X 2) z 2 = 0 ∧
      prod (X 4) z 9 = 0 ∧ prod (X 4) z 8 = 0 := by
    rcases short with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨a,b,c,d⟩ := zero
  rw [lo (.inl rfl),(h.pivot.1 z).1,zero_add,term,h.dual_units.1,mul_one] at a
  rw [hi (.inl rfl),(h.pivot.1 z).2,zero_add,term,h.dual_units.2,mul_one] at c
  rw [lo (.inr rfl),term,a,zero_mul,add_zero] at b
  rw [hi (.inr rfl),term,c,zero_mul,add_zero] at d
  obtain ⟨u,v⟩ := h.pivot.2 z b d
  have lhs : prod (X 2) z = P.V 10 z • P.W 10 + P.V 15 z • P.W 15 := by
    funext k
    rw [P.rule]
    have list : ∀ i : I, numbered i (X 2) ≠ 0 →
        i ∈ ({0,2,3,6,7,10,11,14,15} : Finset I) := by decide +kernel
    rw [← sum_subset (s₁:=({0,2,3,6,7,10,11,14,15} : Finset I)) (subset_univ _)
      (f:=fun i => P.U i (X 2) * P.V i z * P.W i k)
      (fun i _ hi => by rw [h,not_ne_iff.mp (mt (list i) hi),zero_mul,zero_mul])]
    have j : P.V 11 z = 0 := f 11 (by decide +kernel)
    have l : P.V 14 z = 0 := f 14 (by decide +kernel)
    have i : P.V 2 z = 0 := f 2 (by decide +kernel)
    have m : P.V 7 z = 0 := f 7 (by decide +kernel)
    have n : numbered 10 (X 2) = 1 := by decide +kernel
    have o : numbered 15 (X 2) = 1 := by decide +kernel
    simp [u,v,a,j,l,i,m,h 10,h 15,n,o]
  have vanish (m : ℕ) (test : Check m 7 0) : Probe m (prod (X 2) z) = 0 := by
    have kill (i : I) (hi : numbered i (X 7) ≠ 0) :=
      (h.image i (by decide +kernel) (by decide +kernel) hi).read test
    simp [lhs,kill 10 (by decide +kernel),kill 15 (by decide +kernel)]
  have nonzero : Probe 1755 (prod (X 2) z) ≠ 0 ∨ Probe 877 (prod (X 2) z) ≠ 0 := by
    rcases short with rfl|rfl|rfl <;> decide +kernel
  exact nonzero.elim (· (vanish 1755 (by decide +kernel))) (· (vanish 877 (by decide +kernel)))
end ElevenBound
end
#print axioms ElevenBound.Fixed.pivot
#print axioms ElevenBound.Fixed.dual_contradiction
