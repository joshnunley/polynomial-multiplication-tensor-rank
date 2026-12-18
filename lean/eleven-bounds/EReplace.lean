import EMaximum
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


theorem Program.sum_forms (P : Program) : ∑ i, P.U i = ∑ i, numbered i := by
  obtain ⟨σ,h⟩ := P.numbering
  rw [← Equiv.sum_comp σ P.U]
  exact sum_congr rfl fun i _ => h i

theorem Program.exchange (P : Program) {f : L} {g : R} {k : Fin 11}
    (he : ∀ (x : A) (y : B), prod x y k = f x * g y)
    (i : I) (hi : P.W i k ≠ 0) : P.U i = f := by
  let u (j : I) := if j=i then f else P.U j
  let v (j : I) := if j=i then g else P.V j
  let w (j : I) (l : Fin 11) := if j=i then P.W i l else P.W j l + P.W j k * P.W i l
  have rule : Computes prod u v w := by
    intro x y l
    let adjust (j : I) := P.U j x * P.V j y * P.W j k * P.W i l
    have point (j) : u j x * v j y * w j l =
        P.U j x * P.V j y * P.W j l + adjust j +
          if j=i then f x * g y * P.W i l else 0 := by
      by_cases h : j=i
      · subst j
        simp only [u,v,w,if_true,adjust,one_of_ne hi,mul_one,twice,zero_add]
      simp [u,v,w,h,adjust,mul_add,mul_assoc]
    simp_rw [point]
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos (mem_univ i),← P.rule]
    unfold adjust
    rw [← sum_mul,← P.rule,he,add_assoc,twice,add_zero]
  have hh : ∑ j, u j = ∑ j, P.U j :=
    (Program.sum_forms ⟨u,v,w,rule⟩).trans P.sum_forms.symm
  rw [← add_sum_erase _ u (mem_univ i),← add_sum_erase _ P.U (mem_univ i)] at hh
  have sub : ∑ j ∈ univ.erase i, u j = ∑ j ∈ univ.erase i, P.U j :=
    sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  rw [sub] at hh
  simpa [u] using (add_right_cancel hh).symm

def Fixed (P : Program) := ∀ j, P.U j = numbered j

theorem Program.ordered (P : Program) : ∃ Q : Program, Fixed Q := by
  obtain ⟨σ,h⟩ := P.numbering
  have he : Computes prod (P.U ∘ σ) (P.V ∘ σ) (P.W ∘ σ) := by
    intro x y k
    exact (P.rule x y k).trans (Equiv.sum_comp σ (fun i =>
      P.U i x * P.V i y * P.W i k)).symm
  exact ⟨⟨_,_,_,he⟩,h⟩

theorem Fixed.rational {P : Program} (h : Fixed P) {f : L} {g : R} {k : Fin 11}
    (he : ∀ (x : A) (y : B), prod x y k = f x * g y)
    {i : I} (a : A) (b : B) (ha : f a = 1) (hb : g b = 1)
    (uniq : ∀ j : I, numbered j = f → j = i) : P.V i = g := by
  have one (y : B) : g y = P.U i a * P.V i y * P.W i k := by
    have e := P.rule a y k
    rw [he,ha,one_mul,sum_eq_single i] at e
    · exact e
    · intro j _ hj
      have z : P.W j k = 0 := by
        by_contra no
        exact hj (uniq j ((h j).symm.trans (P.exchange he j no)))
      simp [z]
    · simp
  have hw : P.W i k ≠ 0 := fun z => by simpa [hb,z] using one b
  have hv := P.exchange he i hw
  apply LinearMap.ext
  intro y
  simpa [hv,ha,one_of_ne hw] using (one y).symm

end ElevenBound
end

#print axioms ElevenBound.Program.exchange
#print axioms ElevenBound.Program.ordered
#print axioms ElevenBound.Fixed.rational
