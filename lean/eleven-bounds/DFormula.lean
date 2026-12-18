import DShift
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}

abbrev Map (m n : ℕ) := Vec F n →ₗ[F] Form F m

structure Formula (m n : ℕ) where
  u : I → Form F (m+1)
  v : I → Form F (n+1)
  w : I → Pol
  law : ∀ x y, pack x * pack y = ∑ i, (u i x * v i y) • w i

theorem from_scheme (h : m+n=10) (r : 14 ∈ ExactShortProducts.costs 3 (m+1) (n+1)) :
    Nonempty (Formula m n) := by
  obtain ⟨u,v,w,hw⟩ := r
  let z : I → Vec F 11 := fun i k => w i k
  refine ⟨⟨u,v,fun i => pack (z i),fun x y => ?_⟩⟩
  have eq : (fun k : Fin 11 => conv x y k) = ∑ i, (u i x * v i y) • z i := by
    funext j
    simpa [sum_apply,z] using hw x y j (by omega)
  rw [← pack_product h,eq,map_sum]
  simp

variable (D : Formula m n)

def Formula.swap : Formula n m where
  u := D.v
  v := D.u
  w := D.w
  law x y := by
    rw [mul_comm,D.law]
    exact sum_congr rfl fun i _ => by rw [mul_comm (D.u i y)]

def Formula.delta (i : I) : Map m n where
  toFun y := D.v i (base y) • ((D.u i).comp up) - D.v i (up y) • ((D.u i).comp base)
  map_add' y z := by simp [add_smul]; abel
  map_smul' a y := by simp [smul_sub,mul_smul]

theorem Formula.delta_eq (i : I) (y : Vec F n) (x : Vec F m) :
    D.delta i y x = D.u i (up x) * D.v i (base y) - D.u i (base x) * D.v i (up y) := by
  simp [delta,mul_comm]

theorem line_bound {W : Type} [AddCommGroup W] [Module F W] (x : W) :
    finrank F (line x) ≤ 1 := by
  by_cases h : x = 0
  · subst x
    rw [show line (0:W) = ⊥ from bot_unique ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.zero_mem _)),finrank_bot]
    decide
  exact (finrank_span_singleton h).le

theorem Formula.thin (i : I) : small (D.delta i) := by
  let u := (D.u i).comp (up (n:=m))
  let v := (D.u i).comp (base (n:=m))
  have le : (D.delta i).range ≤ line u ⊔ line v := by
    rintro z ⟨y,rfl⟩
    change D.v i (base y) • u - D.v i (up y) • v ∈ _
    apply Submodule.sub_mem
    · exact (show line u ≤ line u ⊔ line v from le_sup_left) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
    · exact (show line v ≤ line u ⊔ line v from le_sup_right) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  have g := (line u).finrank_sup_add_finrank_inf_eq (line v)
  have h1 := line_bound u
  have h2 := line_bound v
  apply (Submodule.finrank_mono le).trans
  exact (Nat.le_add_right _ _).trans (g.le.trans (Nat.add_le_add h1 h2))

end Disp
end

#print axioms Disp.from_scheme
#print axioms Disp.Formula.delta_eq
#print axioms Disp.Formula.thin
