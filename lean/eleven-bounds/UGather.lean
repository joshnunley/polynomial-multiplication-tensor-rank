import UPlaces
noncomputable section
namespace ShiftSpace
open Module Submodule LinearMap Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

variable {m n c e s : ℕ}

/-- Three input coordinates at a quadratic place. -/
def triple (Q p : K[X]) : Fin 3 → K :=
  let a := (p %ₘ Q).coeff 0
  let b := (p %ₘ Q).coeff 1
  ![a,b,a+b]

def pr (K : Type*) [Field K] (i : Fin 3) : Vec K 3 →ₗ[K] K := LinearMap.proj i

def gather (Q : K[X]) : Vec K 3 →ₗ[K] K[X] :=
  (modByMonicHom Q).comp
    (((pr K) 0).smulRight (1:K[X]) +
     ((pr K) 2 - (pr K) 0 - (pr K) 1 : Vec K 3 →ₗ[K] K).smulRight X +
     ((pr K) 1).smulRight (X^2))

theorem affine (Q p : K[X]) (hm : Q.Monic) (hd : Q.natDegree = 2) :
    p %ₘ Q = C ((p %ₘ Q).coeff 0) + C ((p %ₘ Q).coeff 1) * X := by
  have low := degree_modByMonic_lt p hm
  rw [degree_eq_natDegree hm.ne_zero,hd] at low
  ext i
  rw [coeff_add,coeff_C,coeff_C_mul,coeff_X]
  rcases i with _ | _ | i
  · simp
  · simp
  · simp [(degree_lt_iff_coeff_zero _ _).mp low (i+2) (by omega)]

theorem gather_mul (Q p r : K[X]) (hm : Q.Monic) (hd : Q.natDegree = 2) :
    gather Q (fun i => triple Q p i * triple Q r i) = (p*r) %ₘ Q := by
  rw [mul_modByMonic]
  apply congrArg (modByMonicHom Q)
  conv_rhs => rw [affine Q p hm hd,affine Q r hm hd]
  simp [pr,triple,smul_eq_C_mul]
  ring

#print axioms gather_mul

/-- Slot costs are one for a rational point, three for a quadratic,
and one for the optional coefficient at infinity. -/
abbrev Price (K : Type*) (c e : ℕ) := K ⊕ ((Fin c × Fin 3) ⊕ Fin e)
variable (P : Places K c)

def Places.form (e m : ℕ) (i : ℕ) : Price K c e → K
  | .inl a => a^i
  | .inr (.inl (k,l)) => triple (P.Q k) (X^i) l
  | .inr (.inr _) => if i=m then 1 else 0

def Places.project (e : ℕ) (k : Fin c) : (Price K c e → K) →ₗ[K] Vec K 3 :=
  LinearMap.pi fun l => LinearMap.proj (.inr (.inl (k,l)))

def Places.decode (e : ℕ) : (Price K c e → K) →ₗ[K] Samples K c e :=
  LinearMap.prod
    (LinearMap.pi fun t => match t with
      | .inl a => (LinearMap.proj (Sum.inl a)).smulRight (1:K[X])
      | .inr k => (gather (P.Q k)).comp (Places.project (K:=K) e k))
    (LinearMap.pi fun j => LinearMap.proj (.inr (.inr j)))

theorem Places.basis_check (e : ℕ) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    P.decode e (fun t => P.form e m i t * P.form e n j t) =
    P.observe e (X^(i+j)) (m+n) := by
  apply Prod.ext
  · funext k
    rcases k with a | k
    · simp [decode,form,observe,factor,modByMonic_X_sub_C_eq_C_eval,pow_add,smul_eq_C_mul]
    · change gather (P.Q k) (fun t =>
        triple (P.Q k) (X^i) t * triple (P.Q k) (X^j) t) = X^(i+j) %ₘ P.Q k
      rw [pow_add,gather_mul _ _ _ (P.good k).1 (P.good k).2.1]
  · funext k
    change (if i=m then (1:K) else 0) * (if j=n then 1 else 0) = (X^(i+j) : K[X]).coeff (m+n)
    rw [coeff_X_pow]
    split_ifs <;> first | omega | simp

#print axioms Places.basis_check

end ShiftSpace
end
