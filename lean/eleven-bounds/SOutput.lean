import SWords
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

def hankel (x : ℕ) : Sq := fun i j => bit x (i.val+j.val)

theorem hankel_col (m x : ℕ) (hm : m < 64) (j : Fin 6) :
    takeRows m (hankel x) j = if parity (m &&& (x >>> j.val)) then 1 else 0 := by
  rw [← dot_eq (e:=6) hm (by decide)]
  change ∑ i : Fin 6, bit m i.val * bit x (i.val+j.val) =
    ∑ i : Fin 6, bit m i.val * bit (x >>> j.val) i.val
  exact sum_congr rfl fun i _ => by rw [bit_shift,Nat.add_comm]

def addPart (m x j a : ℕ) : ℕ := if parity (m &&& (x >>> j)) then a else 0

def Row.probe (r : Row) (x : ℕ) : ℕ :=
  addPart r.mask x 0 r.a ^^^ addPart r.mask x 1 r.b ^^^ addPart r.mask x 2 r.c ^^^
  addPart r.mask x 3 r.d3 ^^^ addPart r.mask x 4 r.f ^^^ addPart r.mask x 5 r.g

theorem addPart_ok (m x : ℕ) (j : Fin 6) (a : ℕ) (hm : m < 64) :
    vec d e (addPart m x j a) = takeRows m (hankel x) j • vec d e a := by
  rw [hankel_col _ _ hm,addPart]
  split <;> simp

theorem Row.probe_eq (r : Row) (x : ℕ) (h : r.mask < 64) :
    vec d e (r.probe x) = r.linear d e (takeRows r.mask (hankel x)) := by
  simp only [probe,vec_xor]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (addPart_ok _ _ 0 _ h) (addPart_ok _ _ 1 _ h))
    (addPart_ok _ _ 2 _ h)) (addPart_ok _ _ 3 _ h)) (addPart_ok _ _ 4 _ h))
    (addPart_ok _ _ 5 _ h)

def imageAt (x : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => r.probe x ^^^ imageAt x rs

theorem image_correct {rs : List Row} (h : ∀ r ∈ rs, r.mask < 64) (x : ℕ) :
    send d e rs (hankel x) = vec d e (imageAt x rs) := by
  induction rs with
  | nil => simp [send,imageAt]
  | cons r rs ih =>
    rw [send,LinearMap.add_apply,LinearMap.comp_apply,imageAt,vec_xor,
      r.probe_eq _ (h _ (by simp)),ih (fun a ha => h a (by simp [ha]))]

def reaches (d h : ℕ) (rs : List Row) (xs : List ℕ) : Bool :=
  rs.all (fun r => decide (r.mask < 64)) &&
  (List.range h).all (fun i => imageAt (xs[i]?.getD 0) rs == 2^(d+i))

theorem vec_pow (d : ℕ) (j : Fin e) :
    vec d e (2^(d+j.val)) = (0,MixedSlots.monomial e j) := by
  unfold vec pair splitAt
  simp only [Nat.shiftRight_eq_div_pow,pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    read_unit]
  rw [Nat.mul_mod_right,read_zero]

theorem reaches.unit {rs : List Row} {xs : List ℕ} (h : reaches d e rs xs) (j : Fin e) :
    ∃ x, send d e rs (hankel x) = (0,MixedSlots.monomial e j) := by
  rw [reaches,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have hm (r : Row) (hr : r ∈ rs) : r.mask < 64 :=
    of_decide_eq_true (List.all_eq_true.mp h1 r hr)
  have hx := eq_of_beq (List.all_eq_true.mp h2 j.val (List.mem_range.mpr j.isLt))
  exact ⟨_,(image_correct hm _).trans ((congrArg (vec d e) hx).trans (vec_pow _ j))⟩

end Six
end

#print axioms Six.image_correct
#print axioms Six.reaches.unit
