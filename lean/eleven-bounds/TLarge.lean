import TTransfer
import TExpand
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {D : Circuit}
namespace Arrangement
variable (G : Arrangement D)

theorem expand (q : Four → Pol) (r : Pol) (hr : r ≠ 0)
    (he : ∀ i, pack (G.x i) = r * q i) (U : Space) [FiniteDimensional F U]
    (hit : ∀ i j, ∀ y ∈ G.pair, q i * (q j * pack y) ∈ U) : 9 ≤ finrank F U := by
  have pos (i) : q i ≠ 0 := by
    intro h
    exact pack_nz (G.nz i) (by rw [he,h,mul_zero])
  apply lower_nine (mul_ne_zero (pos 0) (pos 1))
  intro y
  obtain ⟨a,b,c,rfl,u,v,w⟩ := G.split y
  obtain ⟨z,hz,ez⟩ := G.transfer u
  obtain ⟨t,ht,et⟩ := G.transfer v
  rw [he,he,mul_assoc,mul_assoc] at ez et
  have g := mul_left_cancel₀ hr ez
  have k := mul_left_cancel₀ hr et
  rw [map_add,map_add,mul_add,mul_add]
  refine add_mem (add_mem ?_ ?_) ?_
  · rw [mul_comm (q 0) (q 1),mul_assoc,g]
    exact hit 1 2 z hz
  · rw [mul_assoc,k]
    exact hit 0 2 t ht
  rw [mul_assoc]
  exact hit 0 1 c w

theorem seven : 7 ≤ finrank F (more (more (room G.pair))) := by
  apply seventh
  · rw [room_dim]; exact G.pair_dim
  apply G.expand (fun i => pack (G.x i)) 1 one_ne_zero (fun _ => (one_mul _).symm)
  exact fun i j y hy => second _ (second _ (room_in hy))

def HasFactor (x : Line) :=
  ∃ r : Pol, r ≠ 0 ∧ ∀ i, ∃ z : Vec F 2, pack (x i) = r * pack z

theorem nine (h : HasFactor G.x) : 9 ≤ finrank F (more (more (room G.pair))) := by
  obtain ⟨r,hr,h⟩ := h
  choose z hz using h
  apply G.expand (fun i => pack (z i)) r hr hz
  exact fun i j y hy => first _ (first _ (room_in hy))

end Arrangement

end Pencil
end

#print axioms Pencil.Arrangement.expand
#print axioms Pencil.Arrangement.seven
#print axioms Pencil.Arrangement.nine
