import TLines
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {D : Circuit}
namespace Arrangement
variable (G : Arrangement D)

def onGroup {D : Circuit} (s : Finset I) : B →ₗ[F] (↥s → F) where
  toFun y j := D.v j y
  map_add' y z := by ext j; simp
  map_smul' a y := by ext j; simp

def zeroOn {D : Circuit} (s : Finset I) (y : B) := ∀ j ∈ s, D.v j y = 0

def pair : Submodule F B := (onGroup (D:=D) (G.group 0 ∪ G.group 1)).ker

theorem mem_pair {y : B} :
    y ∈ G.pair ↔ zeroOn (D:=D) (G.group 0) y ∧ zeroOn (D:=D) (G.group 1) y := by
  rw [pair,LinearMap.mem_ker]
  constructor
  · intro he
    exact ⟨fun j hj => congrFun he ⟨j,mem_union_left _ hj⟩,
      fun j hj => congrFun he ⟨j,mem_union_right _ hj⟩⟩
  · rintro ⟨h,k⟩
    funext j
    exact (mem_union.mp j.property).elim (h j) (k j)

theorem pair_dim : 3 ≤ finrank F G.pair := by
  let f := onGroup (D:=D) (G.group 0 ∪ G.group 1)
  have eq := f.finrank_range_add_finrank_ker
  have upper : finrank F f.range ≤ finrank F (↥(G.group 0 ∪ G.group 1) → F) :=
    f.range.finrank_le
  have bound := Finset.card_union_le (G.group 0) (G.group 1)
  rw [G.group_size,G.group_size] at bound
  rw [finrank_pi,Fintype.card_coe] at upper
  rw [show finrank F B = 9 by simp [B,Vec]] at eq
  change 3 ≤ finrank F f.ker
  omega

theorem live_inj (i : Four) : Function.Injective (onGroup (D:=D) (G.live i)) := by
  intro y z eq
  apply G.inj i
  funext k
  rw [D.law,D.law]
  apply sum_congr rfl
  intro j _
  by_cases he : D.u j (G.x i) = 0
  · simp [he]
  have e : D.v j y = D.v j z :=
    congrFun eq ⟨j,G.mem_live.mpr ((G.active_iff i j).mp he)⟩
  rw [e]

theorem interpolate (i : Four) (a : I → F) :
    ∃ y : B, ∀ j, j ∉ G.spare → G.owner j ≠ i → D.v j y = a j := by
  have card : Fintype.card B = Fintype.card (↥(G.live i) → F) := by
    simp [B,Vec,G.live_size]
  obtain ⟨y,h⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨G.live_inj i,card⟩).2 (fun j => a j.val)
  exact ⟨y,fun j hj h' => congrFun h ⟨j,G.mem_live.mpr ⟨hj,h'⟩⟩⟩

theorem determine {y z : B} {i : Four}
    (h : ∀ j, j ∉ G.spare → G.owner j ≠ i → D.v j y = D.v j z) : y = z := by
  apply G.live_inj i
  funext j
  obtain ⟨a,b⟩ := G.mem_live.mp j.property
  exact h j a b

theorem pick (y : B) (i : Four) :
    ∃ z : B, ∀ j, j ∉ G.spare → G.owner j ≠ 3 →
      D.v j z = if G.owner j = i then D.v j y else 0 :=
  G.interpolate 3 _

end Arrangement

end Pencil
end

#print axioms Pencil.Arrangement.pair_dim
#print axioms Pencil.Arrangement.interpolate
#print axioms Pencil.Arrangement.determine
