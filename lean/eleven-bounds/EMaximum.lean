import ECopies
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


theorem Program.no_three (P : Program) {f : L} {i j k : I} (hne : i ≠ j)
    (hi : P.U i = f) (hj : P.U j = f) (hk : P.U k = f) : k = i ∨ k = j := by
  classical
  by_contra! bad
  let K := f.ker
  let _ : Fintype K := Fintype.ofFinite _
  have hc : 8 ≤ Fintype.card K := ker_size f
  let g (l : I) := 2 * ∑ y : K, nz (P.U l y)
  have kill (l) (hl : P.U l = f) : g l = 0 := by
    simp [g,nz,hl,fun y : K => LinearMap.mem_ker.mp y.property]
  let a (l : I) := if k=l then 1 else 0
  have hg : ∑ l, (g l + a l) ≤ 14 * Fintype.card K := by
    apply budget_two _ hne
    · simp [kill _ hi,a,bad.1]
    · simp [kill _ hj,a,bad.2]
    intro l
    by_cases h : k=l
    · subst l
      simp [kill _ hk,a]
      omega
    simpa [a,h,g] using ker_price (K:=K) (P.U l)
  unfold g a at hg
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),← mul_sum,sum_comm] at hg
  have lo (y : K) : nz y * 8 ≤ weight P.U y := by
    by_cases hz : y = 0
    · simp [nz,hz]
    simpa [nz,hz] using P.demand (show (y : A) ≠ 0 from fun e => hz (Subtype.ext e))
  have he := sum_le_sum (s:=univ) (fun y _ => lo y)
  rw [← sum_mul,nz_mass] at he
  have l : 2 * ((Fintype.card K - 1)*8) + 1 ≤ 14 * Fintype.card K :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) 1) hg
  omega

theorem Program.nz_form (P : Program) (i : I) : P.U i ≠ 0 := by
  intro e
  have vanish (j) : P.U j (X 1) = 0 := by
    by_cases h : i = j
    · subst j; simp [e]
    obtain ⟨s,hs⟩ := tag_exists (P.U j)
    have cover : Twice P s :=
      ⟨i,j,h,fun x _ => by simp [e],fun _ d => by rw [hs]; exact d⟩
    rw [hs,cover.only]
    decide +kernel
  have ht := P.demand (show X 1 ≠ 0 by decide +kernel)
  simp [weight,vanish,nz] at ht

def numbered (i : I) : L := if i=0 then tag 6 else tag i

theorem Program.numbering (P : Program) : ∃ σ : I ≃ I, ∀ j, P.U (σ j) = numbered j := by
  choose s hs using fun i => tag_exists (P.U i)
  have pos (i) : s i ≠ 0 := by
    intro h
    exact P.nz_form i ((hs i).trans (by rw [h]; exact zero_tag))
  have dup {i j} (ne : i ≠ j) (he : s i = s j) : s i = 6 :=
    Twice.only ⟨i,j,ne,fun x h => by rw [hs]; exact h, fun x h => by rw [hs,← he]; exact h⟩
  have no : ¬ Function.Injective s := by
    intro inj
    obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card s).mpr ⟨inj,rfl⟩).2 0
    exact pos i hi
  obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp no
  have hi := dup ne hij
  have hj := hij.symm.trans hi
  let t (l : I) := if l=i then 0 else s l
  have val (l : I) : P.U l = numbered (t l) := by
    by_cases h : l=i
    · subst l; simp [hs,t,numbered,hi]
    simp [t,h,numbered,hs,pos]
  have inj : Function.Injective t := by
    intro u v h
    by_cases h1 : u=i
    · by_contra huv
      have h2 : v ≠ i := fun hh => huv (h1.trans hh.symm)
      simp [t,h1,h2,Ne.symm (pos v)] at h
    by_cases h2 : v=i
    · simp [t,h1,h2,pos] at h
    simp only [t,if_neg h1,if_neg h2] at h
    by_contra huv
    have du := dup huv h
    have dv := h.symm.trans du
    have toJ (l) (hn : l ≠ i) (he : s l = 6) : l = j :=
      (P.no_three ne ((hs i).trans (by rw [hi])) ((hs j).trans (by rw [hj]))
        ((hs l).trans (by rw [he]))).resolve_left hn
    exact huv ((toJ u h1 du).trans (toJ v h2 dv).symm)
  let σ := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,rfl⟩)
  exact ⟨σ.symm,fun j => (val (σ.symm j)).trans (congrArg numbered (σ.apply_symm_apply j))⟩

end ElevenBound
end

#print axioms ElevenBound.Program.no_three
#print axioms ElevenBound.Program.nz_form
#print axioms ElevenBound.Program.numbering
