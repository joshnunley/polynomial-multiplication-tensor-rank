import EBase
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


theorem budget_two {g : I → ℕ} {c : ℕ} (hg : ∀ i, g i ≤ c)
    {i j : I} (hne : i ≠ j) (hi : g i = 0) (hj : g j = 0) :
    ∑ k, g k ≤ 14 * c := by
  have hh := sum_le_sum (s := univ) (fun k (_ : k ∈ (univ : Finset I)) =>
    show g k + (if k=i then c else 0) + (if k=j then c else 0) ≤ c from by
      by_cases a : k=i
      · subst k; simp [hne,hi]
      by_cases b : k=j
      · subst k; simp [hj,a]
      simpa [a,b] using hg k)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    show Fintype.card I = 16 from rfl,smul_eq_mul] at hh
  omega

theorem ker_price (u : L) {K : Submodule F A} [Fintype K] :
    2 * ∑ x : K, nz (u x) ≤ Fintype.card K := by
  by_cases h : ∃ x : K, u x ≠ 0
  · obtain ⟨x,hx⟩ := h
    have row (y : K) : nz (u y) + nz (u ((y+x : K) : A)) = 1 := by
      simp only [Submodule.coe_add,map_add,one_of_ne hx]
      rcases bit_cases (u y) with e|e <;> simp [e,nz,twice]
    rw [two_mul]
    nth_rw 2 [← Equiv.sum_comp (Equiv.addRight x) (fun y : K => nz (u y))]
    rw [← sum_add_distrib]
    simp only [Equiv.coe_addRight, row, sum_const, card_univ, smul_eq_mul, mul_one, le_refl]
  · push Not at h
    simp [nz,h]

theorem ker_size (f : L) [Fintype f.ker] : 8 ≤ Fintype.card f.ker := by
  by_cases h : ∃ x, f x ≠ 0
  · obtain ⟨x,hx⟩ := h
    let g (y : A) : f.ker := ⟨y-f y • x, by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,one_of_ne hx,mul_one,sub_self]⟩
    have t : Function.Injective (fun y : A => (g y,f y)) := by
      intro y z he
      obtain ⟨ha,hb⟩ := Prod.mk.inj he
      have hc : y-f y • x = z-f z • x := congrArg Subtype.val ha
      rwa [hb,sub_left_inj] at hc
    have d := Fintype.card_le_of_injective _ t
    rw [show Fintype.card A = 16 by simp [A,Vec,F,ZMod.card]] at d
    rw [Fintype.card_prod, show Fintype.card F = 2 from ZMod.card 2] at d
    omega
  · push Not at h
    have t : Function.Injective (fun y : A => (⟨y,LinearMap.mem_ker.mpr (h y)⟩ : f.ker)) :=
      fun _ _ e => congrArg Subtype.val e
    have d := Fintype.card_le_of_injective _ t
    rw [show Fintype.card A = 16 by simp [A,Vec,F,ZMod.card]] at d
    omega

theorem Program.plane (P : Program) {f : L} {i j : I} (hne : i ≠ j)
    (hi : ∀ x, f x = 0 → P.U i x = 0) (hj : ∀ x, f x = 0 → P.U j x = 0)
    {x : A} (hx : x ≠ 0) (hx' : f x = 0) : P.Tight x := by
  classical
  let K := f.ker
  let _ : Fintype K := Fintype.ofFinite _
  have hc : 8 ≤ Fintype.card K := ker_size f
  let g (k : I) := 2 * ∑ y : K, nz (P.U k y)
  have hg : ∑ k, g k ≤ 14 * Fintype.card K :=
    budget_two (fun k => ker_price (P.U k)) hne
      (by simp [g,nz,fun y : K => hi y (LinearMap.mem_ker.mp y.property)])
      (by simp [g,nz,fun y : K => hj y (LinearMap.mem_ker.mp y.property)])
  unfold g at hg
  rw [← mul_sum,sum_comm] at hg
  have lo (y : K) : nz y * 8 ≤ weight P.U y := by
    by_cases hz : y = 0
    · simp [nz,hz]
    simpa [nz,hz] using P.demand (show (y : A) ≠ 0 from fun e => hz (Subtype.ext e))
  refine ⟨hx,le_antisymm ?_ (P.demand hx)⟩
  by_contra! lt
  have lt' : ∑ y : K, nz y * 8 < ∑ y : K, weight P.U y := by
    apply sum_lt_sum (fun y _ => lo y)
    let z : K := ⟨x, LinearMap.mem_ker.mpr hx'⟩
    have hz : z ≠ 0 := fun e => hx (congrArg Subtype.val e)
    exact ⟨z,mem_univ _,by simpa [nz,hz] using (show 8 < weight P.U z from lt)⟩
  rw [← sum_mul,nz_mass] at lt'
  unfold weight at lt'
  change 2 * (∑ y : K, ∑ i : I, nz (P.U i y)) ≤ 14 * Fintype.card K at hg
  have l : 2 * ((Fintype.card K - 1)*8) < 14 * Fintype.card K :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt' (show 0 < 2 from by decide)) hg
  omega

end ElevenBound
end

#print axioms ElevenBound.budget_two
#print axioms ElevenBound.ker_price
#print axioms ElevenBound.Program.plane
