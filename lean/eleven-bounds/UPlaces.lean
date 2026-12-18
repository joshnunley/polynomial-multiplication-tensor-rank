import UQuad
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

variable {m n c e s : ℕ}

structure Places (K : Type*) [Field K] (c : ℕ) where
  Q : Fin c → K[X]
  inj : Function.Injective Q
  good : ∀ i, (Q i).Monic ∧ (Q i).natDegree = 2 ∧ Irreducible (Q i)

variable (P : Places K c)

def Places.factor : K ⊕ Fin c → K[X] := Sum.elim (fun a => X - C a) P.Q

theorem Places.spec (i : K ⊕ Fin c) : (P.factor i).Monic ∧ Irreducible (P.factor i) := by
  rcases i with a | b
  · exact ⟨monic_X_sub_C a,irreducible_X_sub_C a⟩
  · exact ⟨(P.good b).1,(P.good b).2.2⟩

theorem Places.unique : Function.Injective P.factor := by
  have mixed (a : K) (b : Fin c) : X - C a ≠ P.Q b := by
    intro eq
    have t := congrArg natDegree eq
    rw [natDegree_X_sub_C,(P.good b).2.1] at t
    contradiction
  rintro (a|a) (b|b) h
  · change X - C a = X - C b at h
    simpa using h
  · exact (mixed a b h).elim
  · exact (mixed b a h.symm).elim
  · exact congrArg Sum.inr (P.inj h)

def pack (K : Type*) [Field K] (s : ℕ) : Vec K (s+1) →ₗ[K] K[X] :=
  window K (s+1) (fun i => X^i) 0

theorem pack_at (z : Vec K (s+1)) (i : Fin (s+1)) :
    (pack K s z).coeff i.val = z i := by
  simp [pack,window_apply,finsetSum_coeff,coeff_smul,coeff_X_pow,← Fin.ext_iff]

theorem pack_deg (z : Vec K (s+1)) : (pack K s z).natDegree ≤ s := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N h
  rw [pack,window_apply,finsetSum_coeff]
  exact sum_eq_zero fun i _ => by simp [coeff_smul,coeff_X_pow,show N ≠ i.val by omega]

theorem pack_unit (i : ℕ) (hi : i ≤ s) :
    pack K s (unitVec K (s+1) i) = X^i := by
  rw [pack,window_apply,Finset.sum_eq_single (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (s+1))]
  · simp [unitVec]
  · intro j _ ne
    simp [unitVec,show j.val ≠ i from fun e => ne (Fin.ext e)]
  · simp

variable [Fintype K]
theorem Places.total : (∏ i, P.factor i).natDegree = Fintype.card K + 2*c := by
  rw [natDegree_prod _ _ (fun i _ => (P.spec i).1.ne_zero),Fintype.sum_sum_type]
  simp [factor,fun i => (P.good i).2.1,mul_comm]

theorem Places.divides (p : K[X]) (hit : ∀ i, p %ₘ P.factor i = 0) :
    (∏ i, P.factor i) ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ ne
    obtain ⟨a,b⟩ := P.spec i
    obtain ⟨u,v⟩ := P.spec j
    exact b.coprime_iff_not_dvd.mpr fun dv =>
      ne (P.unique (eq_of_monic_of_associated a u (b.associated_of_dvd v dv)))
  · exact fun i _ => (modByMonic_eq_zero_iff_dvd (P.spec i).1).mp (hit i)

#print axioms Places.total
#print axioms Places.divides

/-- The flag e is the number of infinity coordinates (zero or one). -/
abbrev Samples (K : Type*) [Field K] (c e : ℕ) :=
  ((K ⊕ Fin c) → K[X]) × (Fin e → K)

omit [Fintype K] in
def Places.observe (e : ℕ) (p : K[X]) (s : ℕ) : Samples K c e :=
  (fun i => p %ₘ P.factor i, fun _ => p.coeff s)

omit [Fintype K] in
def Places.encode (s e : ℕ) : Vec K (s+1) →ₗ[K] Samples K c e where
  toFun y := P.observe e (pack K s y) s
  map_add' x y := by
    apply Prod.ext
    · funext i
      simp [observe,add_modByMonic]
    · funext i
      simp [observe]
  map_smul' a x := by
    apply Prod.ext
    · funext i
      simp [observe,smul_modByMonic]
    · funext i
      simp [observe,coeff_smul]

theorem Places.recover (count : Fintype.card K + 2*c + e = s+1) (flag : e ≤ 1) :
    ∃ L : Samples K c e →ₗ[K] Vec K (s+1), ∀ i ≤ s, L (P.observe e (X^i) s) = unitVec K (s+1) i := by
  have ker : (P.encode s e).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have div := P.divides (pack K s z) (fun i => congrFun (congrArg Prod.fst hz) i)
    have zero : pack K s z = 0 := by
      by_contra ne
      have lo := natDegree_le_of_dvd div ne
      rw [P.total] at lo
      have hi := pack_deg z
      let j : Fin e := ⟨0,by omega⟩
      have eq : (pack K s z).coeff s = 0 := congrFun (congrArg Prod.snd hz) j
      have bad := leadingCoeff_ne_zero.mpr ne
      rw [← coeff_natDegree,show (pack K s z).natDegree = s by omega] at bad
      exact bad eq
    funext i
    rw [← pack_at z i,zero]
    simp
  obtain ⟨L,h⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  refine ⟨L,fun i hi => ?_⟩
  rw [← pack_unit i hi]
  exact LinearMap.congr_fun h _

#print axioms Places.recover

end ShiftSpace
end
