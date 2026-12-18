import DRows
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}
variable (D : Formula m n)

def cubic (q : ℕ) : Pol := X^(q+3) - X^(q+1)

theorem cubic_ne (q : ℕ) : cubic q ≠ 0 := by
  intro h
  have e := congrArg (fun p : Pol => p.coeff (q+3)) h
  simp [cubic,coeff_X_pow] at e

theorem cubic_step : cubic 1 = X * cubic 0 := by
  unfold cubic
  ring

def polyvec (n q : ℕ) (h : q+3<n) : Vec F n := atom (q+3) h - atom (q+1) (by omega)

@[simp] theorem polyvec_spec (q : ℕ) (h : q+3<n) : pack (polyvec n q h) = cubic q := by
  rw [polyvec,map_sub,unit_pow,unit_pow,cubic]

theorem step_value (u : Form F (m+1)) (a : F)
    (h : ∀ x : Vec F m, u (up x) = a * u (base x)) (i : ℕ) (hi : i < m) :
    u (atom (i+1) (by omega)) = a * u (atom i (by omega)) := by
  have eq1 : up (atom i hi) = atom (i+1) (by omega) := by
    apply pack_inj
    rw [raise,unit_pow,unit_pow,pow_succ']
  have eq2 : base (atom i hi) = atom i (by omega) := by
    apply pack_inj
    rw [lower,unit_pow,unit_pow]
  rw [← eq1,← eq2,h]

theorem cubic_value (u : Form F (m+1)) (a : F)
    (h : ∀ x : Vec F m, u (up x) = a * u (base x))
    {t : Vec F (m+1)} {q : ℕ} (ht : pack t = cubic q) (hq : q+3 ≤ m) : u t = 0 := by
  have ht' : t = polyvec (m+1) q (by omega) := pack_inj (ht.trans (polyvec_spec _ _).symm)
  rw [ht',polyvec,map_sub,step_value u a h (q+2) (by omega),
    step_value u a h (q+1) (by omega),step_value u a h q (by omega)]
  have eq : ∀ b : F, b^3 = b := by decide +kernel
  rw [← mul_assoc,← mul_assoc,show a*a*a = a by simpa [pow_succ] using eq a,sub_self]

theorem Formula.kill_base (i : I) {y : Vec F n} (hy : D.delta i y = 0)
    {t : Vec F (m+1)} {q : ℕ} (ht : pack t = cubic q) (hq : q+3 ≤ m) :
    D.u i t * D.v i (base y) = 0 := by
  by_cases h : D.v i (base y) = 0
  · exact mul_eq_zero_of_right _ h
  have recu : ∀ x : Vec F m, D.u i (up x) = (D.v i (up y) / D.v i (base y)) * D.u i (base x) := by
    intro x
    have hx := D.delta_eq i y x
    rw [hy,LinearMap.zero_apply,eq_comm,sub_eq_zero] at hx
    rw [mul_comm,← mul_div_assoc,eq_div_iff h,hx]
  rw [cubic_value _ _ recu ht hq,zero_mul]

theorem Formula.kill_up (i : I) {y : Vec F n} (hy : D.delta i y = 0)
    {t : Vec F (m+1)} {q : ℕ} (ht : pack t = cubic q) (hq : q+3 < m) :
    D.u i t * D.v i (up y) = 0 := by
  let x := polyvec m q hq
  have eq : base x = t := pack_inj (by rw [lower,ht]; exact polyvec_spec _ _)
  have hx := D.delta_eq i y x
  rw [hy,LinearMap.zero_apply,eq_comm,sub_eq_zero,eq,eq_comm] at hx
  rw [hx]
  apply D.kill_base i hy (q:=q+1) _ (by omega)
  rw [raise,show pack x = cubic q from polyvec_spec _ _,cubic,cubic,mul_sub,← pow_succ',← pow_succ']

end Disp
end

#print axioms Disp.cubic_value
#print axioms Disp.Formula.kill_base
#print axioms Disp.Formula.kill_up
