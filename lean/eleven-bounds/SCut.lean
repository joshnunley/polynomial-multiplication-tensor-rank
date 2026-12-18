import SHit
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

variable {h : ℕ} {rs : List Row} {xs : List ℕ}
def matrix (a : Col) := outer (read 6 a.1) (read 6 a.2)

theorem reaches.hit (z : reaches d h rs xs)
    (P : Finset Col) (n : P.card ≤ h+k) (hp : ∀ x, send d h rs (hankel x) ∈
    Submodule.span F ((send d h rs ∘ matrix) '' (P : Set Col))) :
    Hit d h k (atoms d rs) := by
  let L := P.image (send d h rs ∘ matrix)
  apply hit_from L (card_image_le.trans n)
  · intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact in_atoms _ _ _
  · intro y
    have eq : (0,y) = ∑ i : Fin h, y i • ((0,MixedSlots.monomial h i) : Plane d h) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      funext j
      simp [Prod.snd_sum,Finset.sum_apply,MixedSlots.monomial]
    rw [eq]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨a,ha⟩ := reaches.unit z i
    apply Submodule.smul_mem
    rw [← ha]
    simpa only [L,coe_image] using hp a

def vanish (rs : List Row) (u : ℕ) := rs.all fun r => !(parity (u &&& r.mask))

theorem send_zero (u v : ℕ) (hu : u < 64) (eq : vanish rs u) :
    send d e rs (matrix (u,v)) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [vanish,List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at eq
    have g : dot r.mask (read 6 u) = 0 := by
      have he : dot r.mask (read 6 u) = dot u (read 6 r.mask) :=
        by simp [dot,read,mul_comm]
      rw [he,dot_eq hu (by decide),eq.1]
      rfl
    rw [send,LinearMap.add_apply,ih eq.2,LinearMap.comp_apply,add_zero]
    change r.linear d e (takeRows r.mask (outer (read 6 u) (read 6 v))) = 0
    rw [take_outer,g,zero_smul,map_zero]

def Covers (S : Finset Col) : Prop :=
  ∀ x, hankel x ∈ Submodule.span F (matrix '' (S : Set Col))

def number (S : Finset Col) (q : List ℕ) := (S.filter (fun a => a.1 ∈ q)).card

def Rule (q : List ℕ) (n : ℕ) : Prop :=
  ∀ S : Finset Col, Covers S → (∀ a ∈ S, a.1 < 64) → S.card = 16 → number S q ≤ n

theorem cut {q : List ℕ} {t : ℕ} (hn : 16 ≤ t+1+(h+k)) (hr : reaches d h rs xs)
    (he : e ≤ h) (kill : ∀ u ∈ q, vanish rs u) (cert : ¬ Hit d e k (atoms d rs)) :
    Rule q t := by
  intro S hs h64 hc
  by_contra! bad
  let P := S.filter (fun a => a.1 ∉ q)
  have size : P.card ≤ h+k := by
    have g := S.card_filter_add_card_filter_not (fun a => a.1 ∈ q)
    unfold number at bad
    unfold P
    omega
  apply cert
  apply Hit.trim _ he
  apply reaches.hit hr P size
  intro x
  let W := Submodule.span F ((send d h rs ∘ matrix) '' (P : Set Col))
  have le : Submodule.span F (matrix '' (S : Set Col)) ≤ W.comap (send d h rs) := by
    apply Submodule.span_le.mpr
    rintro t ⟨a,ha,rfl⟩
    change send d h rs (matrix a) ∈ W
    by_cases g : a.1 ∈ q
    · rw [show send d h rs (matrix a) = 0 from send_zero _ _ (h64 _ ha) (kill _ g)]
      exact W.zero_mem
    exact Submodule.subset_span ⟨a,mem_filter.mpr ⟨ha,g⟩,rfl⟩
  exact le (hs x)

end Six
end

#print axioms Six.reaches.hit
#print axioms Six.send_zero
#print axioms Six.cut
