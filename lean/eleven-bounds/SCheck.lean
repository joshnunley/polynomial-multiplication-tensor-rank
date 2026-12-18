import SParity
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

def digit (width tbl i : ℕ) := (tbl >>> (width*i)) % 2^width

theorem digit_lt (w t i : ℕ) : digit w t i < 2^w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

def accept (d e tbl side : ℕ) (a : Col) : Bool :=
  if a.1 = 0 then a.2 % 2^e == 0 else
    let p := digit e tbl a.1
    decide (a.1 < 2^d) && p != 0 && parity (p &&& a.2) == side.testBit a.1

theorem accept.eq {tbl side : ℕ} {a : Col} (le : e ≤ 16) (ok : accept d e tbl side a)
    (ne : a.1 ≠ 0) : a.1 < 2^d ∧ digit e tbl a.1 ≠ 0 ∧
      dot (digit e tbl a.1) (read e a.2) = bit side a.1 := by
  simp only [accept,if_neg ne,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  refine ⟨of_decide_eq_true ok.1.1,ok.1.2,?_⟩
  rw [dot_eq (digit_lt _ _ _) le,ok.2]
  rfl

theorem accept.clean {tbl side : ℕ} (le : e ≤ 16) (ok : ∀ a ∈ A, accept d e tbl side a) :
    Six.clean d e A := by
  intro a ha he
  have h := ok a ha
  have eq : a.1 = 0 := by
    by_contra hn
    exact hn (read_injective (accept.eq le h hn).1 (Nat.two_pow_pos d) (he.trans (read_zero _).symm))
  have z : a.2 % 2^e = 0 := by simpa [accept,eq] using h
  have g : read e (a.2 % 2^e) = read e a.2 := by
    funext j
    simp [read,bit,Nat.testBit_mod_two_pow,j.isLt]
  rw [← g,z,read_zero]

theorem no_one {tbl side : ℕ} (he : 0 < e) (le : e ≤ 16)
    (ok : ∀ a ∈ A, accept d e tbl side a) : ¬ Hit d e 1 A := by
  rintro ⟨U,dimU,h⟩
  obtain ⟨p,ne,q,a,ha,rfl⟩ := h.one (accept.clean le ok) dimU he
  have an : a.1 ≠ 0 := fun z => ne (by rw [z,read_zero])
  obtain ⟨ha1,ha2,_⟩ := accept.eq le (ok a ha) an
  obtain ⟨y,hy⟩ := detects ha2 (digit_lt _ _ _)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let proj := LinearMap.proj (R:=F) (φ:=fun _ : Fin d => F) j
  let f : Plane d e →ₗ[F] F :=
    (dot (digit e tbl a.1)).comp (LinearMap.snd _ _ _) -
    (bit side a.1) • (proj.comp (LinearMap.fst _ _ _))
  have kill : ∀ b ∈ A, read d b.1 ∈ U → pair d e b ∈ f.ker := by
    intro b hb hu
    rw [LinearMap.mem_ker]
    rcases q _ hu with z|z
    · rw [show pair d e b = 0 from Prod.ext z (accept.clean le ok b hb z),map_zero]
    have bn : b.1 ≠ 0 := fun g => ne (by rw [← z,g,read_zero])
    obtain ⟨hb1,_,hb2⟩ := accept.eq le (ok b hb) bn
    have eq := read_injective hb1 ha1 z
    have h1 : read d a.1 j = 1 := ElevenBound.one_of_ne hj
    change dot (digit e tbl a.1) (read e b.2) - bit side a.1 * read d b.1 j = 0
    rw [eq] at hb2 ⊢
    rw [hb2,h1,mul_one,sub_self]
  have g : dot (digit e tbl a.1) y - bit side a.1 * (0:V d) j = 0 :=
    h f.ker kill 0 U.zero_mem y
  exact hy (by simpa using g)

theorem verified {tbl side : ℕ} (he : 0 < e) (le : e ≤ 16)
    (ok : A.all (accept d e tbl side)) : ¬ Hit d e 1 A :=
  no_one he le (List.all_eq_true.mp ok)

end Six
end

#print axioms Six.no_one
#print axioms Six.verified
