import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Machine-checked *upper* bounds for every split giving eleven coefficients.
The formulae encode actual linear forms over the indicated prime field. -/

namespace ElevenProducts

open Finset
abbrev Term := ℕ × ℕ × ℕ
abbrev Formula := List Term

def digit (p n i : ℕ) := n / p^i % p

def coeff (p : ℕ) (xs : Formula) (i j k : ℕ) : ℕ :=
  (xs.map fun w => digit p w.1 i * digit p w.2.1 j * digit p w.2.2 k).sum

def test (p a b r : ℕ) (xs : Formula) : Bool :=
  (xs.length == r) && ((List.range a).all fun i => (List.range b).all fun j =>
    (List.range 11).all fun k => coeff p xs i j k % p == (if i + j = k then 1 else 0))

def run {p a b : ℕ} (xs : Formula) (x : Fin a → ZMod p) (y : Fin b → ZMod p)
    (k : Fin 11) : ZMod p :=
  (xs.map fun w =>
    (∑ i : Fin a, (digit p w.1 i : ZMod p) * x i) *
    (∑ j : Fin b, (digit p w.2.1 j : ZMod p) * y j) *
    (digit p w.2.2 k : ZMod p)).sum

def Realizes (p a b r : ℕ) (xs : Formula) : Prop :=
  xs.length = r ∧ ∀ (x : Fin a → ZMod p) (y : Fin b → ZMod p) (k : Fin 11),
    run xs x y k = ∑ i : Fin a, ∑ j : Fin b, if i.val + j.val = k.val then x i * y j else 0

theorem expand {p a b : ℕ} (xs : Formula) (x : Fin a → ZMod p) (y : Fin b → ZMod p)
    (k : Fin 11) :
    run xs x y k = ∑ i : Fin a, ∑ j : Fin b, (coeff p xs i j k : ZMod p) * x i * y j := by
  induction xs with
  | nil => simp [run, coeff]
  | cons w xs ih =>
    unfold run coeff at ih ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_mul,
      Finset.sum_add_distrib]
    rw [ih]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl

theorem sound {p a b r : ℕ} {xs : Formula} (h : test p a b r xs = true) :
    Realizes p a b r xs := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  refine ⟨h.1, fun x y k => ?_⟩
  rw [expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← ZMod.natCast_mod, h.2 i i.isLt j j.isLt k k.isLt]
  split <;> simp

set_option maxHeartbeats 10000000

def f2_1 : Formula :=
  [(1,1,1), (1,2,2), (1,4,4), (1,8,8),
   (1,16,16), (1,32,32), (1,64,64), (1,128,128),
   (1,256,256), (1,512,512), (1,1024,1024)]

theorem upper2_1 : Realizes 2 1 11 11 f2_1 :=
  sound (by decide +kernel)

def f2_2 : Formula :=
  [(2,2,6), (1,1,3), (3,3,2), (2,8,24),
   (1,4,12), (3,12,8), (2,32,96), (1,16,48),
   (3,48,32), (2,128,384), (1,64,192), (3,192,128),
   (2,512,1536), (1,256,768), (3,768,512)]

theorem upper2_2 : Realizes 2 2 10 15 f2_2 :=
  sound (by decide +kernel)

def f2_3 : Formula :=
  [(4,256,1728), (1,8,216), (7,504,224), (2,16,144),
   (3,24,240), (7,448,288), (6,48,160), (2,128,576),
   (6,384,960), (3,192,320), (5,360,192), (4,4,18),
   (1,1,9), (7,7,14), (6,3,10), (5,6,12),
   (3,5,6)]

theorem upper2_3 : Realizes 2 3 9 17 f2_3 :=
  sound (by decide +kernel)

def f2_4 : Formula :=
  [(8,128,1988), (1,1,101), (15,255,140), (2,1,18),
   (1,2,202), (2,32,332), (14,15,144), (4,64,808),
   (12,192,756), (10,160,404), (6,109,184), (13,219,92),
   (11,182,24), (7,125,180), (5,152,108), (9,196,36),
   (12,147,72)]

theorem upper2_4 : Realizes 2 4 8 17 f2_4 :=
  sound (by decide +kernel)

def f2_5 : Formula :=
  [(16,64,1806), (1,1,903), (31,127,762), (22,91,774),
   (13,54,516), (27,109,258), (26,58,630), (9,105,350),
   (29,29,994), (20,116,808), (19,83,404), (7,39,700),
   (18,114,882), (23,23,332), (11,75,664), (28,92,574),
   (5,101,490), (25,57,980)]

theorem upper2_5 : Realizes 2 5 7 18 f2_5 :=
  sound (by decide +kernel)

def f2_6 : Formula :=
  [(1,1,259), (2,2,242), (3,3,302), (6,6,932),
   (7,7,28), (8,8,360), (21,21,56), (22,22,784),
   (25,25,280), (27,27,304), (32,32,1120), (38,38,968),
   (42,42,392), (45,45,32), (50,50,448), (54,54,872),
   (58,58,168)]

theorem upper2_6 : Realizes 2 6 6 17 f2_6 :=
  sound (by decide +kernel)

def f3_1 : Formula :=
  [(1,1,1), (1,3,3), (1,9,9), (1,27,27),
   (1,81,81), (1,243,243), (1,729,729), (1,2187,2187),
   (1,6561,6561), (1,19683,19683), (1,59049,59049)]

theorem upper3_1 : Realizes 3 1 11 11 f3_1 :=
  sound (by decide +kernel)

def f3_2 : Formula :=
  [(3,9,33), (1,1,19), (4,13,24), (7,16,21),
   (3,243,891), (1,27,513), (4,351,648), (7,432,567),
   (3,2187,10935), (1,729,5103), (4,2916,2187), (3,19683,98415),
   (1,6561,45927), (4,26244,19683)]

theorem upper3_2 : Realizes 3 2 10 14 f3_2 :=
  sound (by decide +kernel)

def f3_3 : Formula :=
  [(9,6561,59067), (1,1,13123), (13,9841,19680), (16,12301,17220),
   (3,6451,33189), (3,15199,52869), (25,9790,18093), (12,11401,19689),
   (22,10624,18351), (19,12793,6528), (22,4674,9252), (21,7720,16191),
   (10,3477,17604), (10,11125,15159), (12,9214,42846)]

theorem upper3_3 : Realizes 3 3 9 15 f3_3 :=
  sound (by decide +kernel)

def f3_4 : Formula :=
  [(27,2187,59067), (1,1,13123), (40,3280,19680), (70,5740,17220),
   (9,5103,39369), (36,729,19689), (75,1159,5397), (64,3477,7959),
   (31,3871,9213), (57,4264,4674), (19,6232,8118), (76,4674,18696),
   (66,2653,3477), (37,1399,15159), (22,6031,18351)]

theorem upper3_4 : Realizes 3 4 8 15 f3_4 :=
  sound (by decide +kernel)

def f3_5 : Formula :=
  [(81,729,59067), (1,1,13123), (121,1093,19680), (151,1366,17220),
   (66,466,3477), (199,1399,15159), (184,1657,18351), (27,1701,39369),
   (108,243,19689), (57,2077,4674), (100,1858,8118), (157,300,18696),
   (75,1159,5397), (226,1290,7959), (193,1684,9213)]

theorem upper3_5 : Realizes 3 5 7 15 f3_5 :=
  sound (by decide +kernel)

def f3_6 : Formula :=
  [(1,1,13123), (364,364,59040), (637,637,36900), (243,243,59067),
   (4,4,19689), (7,7,39369), (100,100,14022), (400,400,50184),
   (619,619,32472), (226,226,27639), (679,679,37773), (430,430,12591),
   (199,199,47079), (670,670,10431), (466,466,55053)]

theorem upper3_6 : Realizes 3 6 6 15 f3_6 :=
  sound (by decide +kernel)

#print axioms sound
#print axioms upper2_1
#print axioms upper2_5
#print axioms upper3_6

end ElevenProducts
