import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Counting lower bounds for full polynomial products over prime fields. -/

namespace ShortProducts

open Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {a b r : ℕ}
abbrev Vec (K : Type*) (d : ℕ) := Fin d → K

def conv (x : Vec K a) (y : Vec K b) (k : ℕ) : K :=
  ∑ i : Fin a, ∑ j : Fin b, if i.val + j.val = k then x i * y j else 0

/- Direct proof by the first nonzero coefficient in each factor. -/
omit [Fintype K] in
theorem injective {x : Vec K a} (hx : x ≠ 0) {y z : Vec K b}
    (eq : ∀ k < a+b-1, conv x y k = conv x z k) : y = z := by
  by_contra ne
  let A := univ.filter fun i => x i ≠ 0
  let B := univ.filter fun j => y j ≠ z j
  have hA : A.Nonempty := by
    by_contra h
    exact hx (funext fun i => by
      by_contra hi
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  have hB : B.Nonempty := by
    by_contra h
    exact ne (funext fun j => by
      by_contra hj
      exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  let i := A.min' hA
  let j := B.min' hB
  have xi : x i ≠ 0 := (mem_filter.mp (A.min'_mem hA)).2
  have yj : y j ≠ z j := (mem_filter.mp (B.min'_mem hB)).2
  have h := sub_eq_zero.mpr (eq (i.val+j.val) (by omega))
  unfold conv at h
  rw [← sum_sub_distrib] at h
  simp only [← sum_sub_distrib] at h
  rw [sum_eq_single i] at h
  · rw [sum_eq_single j] at h
    · simp [← mul_sub, xi, sub_ne_zero.mpr yj] at h
    · intro l _ hl
      have hn : i.val + l.val ≠ i.val + j.val := by omega
      rw [if_neg hn, if_neg hn, sub_self]
    · simp
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    by_cases e : k.val + l.val = i.val + j.val
    · by_cases h₁ : x k = 0
      · simp [h₁]
      have h₂ : y l = z l := by
        by_contra h₃
        have hi : i ≤ k := A.min'_le k (mem_filter.mpr ⟨mem_univ _, h₁⟩)
        have hj : j ≤ l := B.min'_le l (mem_filter.mpr ⟨mem_univ _, h₃⟩)
        omega
      simp [h₂]
    · simp [e]
  · simp

abbrev Form (K : Type*) [Field K] (a : ℕ) := (Vec K a) →ₗ[K] K

def Scheme (U : Fin r → Form K a) (V : Fin r → Form K b) (w : Fin r → ℕ → K) : Prop :=
  ∀ (x : Vec K a) (y : Vec K b) (k : ℕ), k < a+b-1 →
    conv x y k = ∑ i, U i x * V i y * w i k

noncomputable def nz {X : Type*} [Zero X] (t : X) : ℕ := if t ≠ 0 then 1 else 0

noncomputable def weight (U : Fin r → Form K a) (x : Vec K a) := ∑ i, nz (U i x)

theorem weight_bound (U : Fin r → Form K a) (V : Fin r → Form K b) (w : Fin r → ℕ → K)
    (h : Scheme U V w) (x : Vec K a) (hx : x ≠ 0) : b ≤ weight U x := by
  let S := univ.filter fun i => U i x ≠ 0
  let project := fun y : Vec K b => fun i : ↥S => V i.val y
  have inj : Function.Injective project := by
    intro y z he
    apply injective hx
    intro k hk
    rw [h x y k hk, h x z k hk]
    apply sum_congr rfl
    intro i _
    by_cases hi : U i x = 0
    · simp [hi]
    have e : V i y = V i z := congrFun he ⟨i,mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    rw [e]
  have hc := Fintype.card_le_of_injective project inj
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hc
  have eq : weight U x = S.card := by
    unfold weight nz S
    rw [sum_boole]
    rfl
  rw [eq]
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card : 1 < Fintype.card K)).mp hc


theorem nz_mass (X : Type*) [Zero X] [Fintype X] : ∑ x : X, nz x = Fintype.card X - 1 := by
  have h : (∑ x : X, (nz x + if x = 0 then 1 else 0 : ℕ)) = Fintype.card X := by
    calc
      _ = ∑ _x : X, 1 := sum_congr rfl fun x _ => by by_cases hx : x = 0 <;> simp [nz, hx]
      _ = _ := by simp
  rw [sum_add_distrib, sum_ite_eq'] at h
  simp at h
  omega

theorem mass_bound (u : Form K a) :
    Fintype.card K * ∑ x, nz (u x) ≤ Fintype.card (Vec K a) * (Fintype.card K - 1) := by
  by_cases h : ∃ v, u v ≠ 0
  · obtain ⟨v,hv⟩ := h
    have shift (c : K) : ∑ x, nz (u x) = ∑ x, nz (u x + c) := by
      let t := (c / u v) • v
      have ht : u t = c := by
        dsimp [t]
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
      have e := Equiv.sum_comp (Equiv.addRight t) (fun x => nz (u x))
      simpa [map_add, ht] using e.symm
    have row (x : Vec K a) : ∑ c, nz (u x + c) = Fintype.card K - 1 :=
      (Equiv.sum_comp (Equiv.addLeft (u x)) nz).trans (nz_mass K)
    calc
      _ = ∑ _c : K, ∑ x, nz (u x) := by simp
      _ = ∑ c : K, ∑ x, nz (u x + c) := sum_congr rfl fun c _ => shift c
      _ ≤ Fintype.card (Vec K a) * (Fintype.card K - 1) := by
        rw [sum_comm]
        simp_rw [row]
        simp
  · push Not at h
    simp [h, nz]

theorem all_weights (U : Fin r → Form K a) :
    Fintype.card K * ∑ x, weight U x ≤ r * (Fintype.card (Vec K a) * (Fintype.card K - 1)) := by
  unfold weight
  rw [sum_comm, mul_sum]
  apply (sum_le_sum (s := univ) fun i _ => mass_bound (U i)).trans
  simp

theorem count (U : Fin r → Form K a) (V : Fin r → Form K b) (w : Fin r → ℕ → K)
    (h : Scheme U V w) :
    Fintype.card K * ((Fintype.card K ^ a - 1) * b) ≤
      r * (Fintype.card K ^ a * (Fintype.card K - 1)) := by
  have lower (x : Vec K a) : nz x * b ≤ weight U x := by
    by_cases hx : x = 0
    · simp [nz, hx]
    · simpa [nz, hx] using weight_bound U V w h x hx
  have le := (Nat.mul_le_mul_left (Fintype.card K)
    (sum_le_sum (s := univ) fun x _ => lower x)).trans (all_weights U)
  rw [← sum_mul, nz_mass] at le
  simpa only [Vec, Fintype.card_fun, Fintype.card_fin] using le

theorem width_one {p : ℕ} [Fact p.Prime] (U : Fin r → Form (ZMod p) 1)
    (V : Fin r → Form (ZMod p) 11) (w : Fin r → ℕ → ZMod p) (h : Scheme U V w) :
    11 ≤ r := by
  let x : Vec (ZMod p) 1 := fun _ => 1
  have hx : x ≠ 0 := by
    intro he
    have eq := congrFun he 0
    exact one_ne_zero eq
  apply (weight_bound U V w h x hx).trans
  unfold weight
  calc
    _ ≤ ∑ _i : Fin r, 1 := sum_le_sum fun i _ => by unfold nz; split <;> decide
    _ = _ := by simp

theorem two_binary (U : Fin r → Form (ZMod 2) 2) (V : Fin r → Form (ZMod 2) 10)
    (w : Fin r → ℕ → ZMod 2) (h : Scheme U V w) : 15 ≤ r := by
  have le := count U V w h
  rw [ZMod.card] at le
  omega

theorem two_ternary (U : Fin r → Form (ZMod 3) 2) (V : Fin r → Form (ZMod 3) 10)
    (w : Fin r → ℕ → ZMod 3) (h : Scheme U V w) : 14 ≤ r := by
  have le := count U V w h
  rw [ZMod.card] at le
  omega


theorem binary_nz (z : ZMod 2) : (nz z : ZMod 2) = z := by
  have hz := ZMod.val_lt z
  have cast := ZMod.natCast_zmod_val z
  have : z = 0 ∨ z = 1 := by
    have h : z.val = 0 ∨ z.val = 1 := by omega
    rcases h with h | h
    · left
      rw [h, Nat.cast_zero] at cast
      exact cast.symm
    · right
      rw [h, Nat.cast_one] at cast
      exact cast.symm
  rcases this with rfl | rfl <;> simp [nz]

theorem three_binary (U : Fin r → Form (ZMod 2) 3) (V : Fin r → Form (ZMod 2) 9)
    (w : Fin r → ℕ → ZMod 2) (h : Scheme U V w) : 17 ≤ r := by
  let f := ∑ i, U i
  have row (x : Vec (ZMod 2) 3) : nz x * 10 ≤ weight U x + nz (f x) := by
    by_cases hx : x = 0
    · simp [hx, nz]
    have le := weight_bound U V w h x hx
    have parity : (weight U x : ZMod 2) = f x := by
      unfold weight f
      rw [Nat.cast_sum, LinearMap.sum_apply]
      exact sum_congr rfl fun i _ => binary_nz _
    by_cases zero : f x = 0
    · have dvd := (ZMod.natCast_eq_zero_iff _ _).mp (parity.trans zero)
      rw [show nz x = 1 by simp [nz, hx]]
      omega
    · rw [show nz x = 1 by simp [nz, hx], show nz (f x) = 1 by simp [nz, zero]]
      omega
  have total := sum_le_sum (s := univ) fun x _ => row x
  rw [← sum_mul, nz_mass, sum_add_distrib] at total
  have bound := all_weights U
  have extra := mass_bound f
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card] at total bound extra
  omega

#print axioms width_one
#print axioms two_binary
#print axioms two_ternary
#print axioms three_binary

end ShortProducts
