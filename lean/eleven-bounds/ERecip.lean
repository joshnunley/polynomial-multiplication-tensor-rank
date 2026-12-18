import ERows
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


def DualRow (r : Row) (D : Block) (i : Fin 8) :=
  Check r.a D.a (2^i.val) ∧ Check r.b D.b (2^i.val) ∧ Check r.c D.c (2^i.val) ∧
    r.d = 0 ∧ ∀ k : Fin 11, r.val k = 0

instance (r : Row) (D : Block) (i : Fin 8) : Decidable (DualRow r D i) := by
  unfold DualRow; infer_instance

theorem dual_read (i : Fin 8) (y : B) : Right (2^i.val) y = y i := by
  have eq : ∀ j k : Fin 8, bit (2^j.val) k = if j=k then 1 else 0 := by decide +kernel
  rw [read_apply]
  simp [eq]

theorem reciprocal {D : Block} {r : List Row}
    (h : ∀ i : Fin 8, DualRow (r[i.val]?.getD default) D i) {p : Pair} (hp : D.Both p) :
    False := by
  obtain ⟨y,hy,ey,_⟩ := hp.1.1
  obtain ⟨z,hz,ez,_⟩ := hp.2.1.1
  obtain ⟨t,ht,et,_⟩ := hp.2.2.1.1
  have e : y + z + t = 0 := by
    funext i
    let s := r[i.val]?.getD default
    obtain ⟨ha,hb,hc,hd,he⟩ := h i
    have g : Probe s.a p.w + Probe s.b p.w + Probe s.c p.w = 0 := by
      have hh (k : Fin 11) : bit s.a k + bit s.b k + bit s.c k = 0 := by
        have h' : s.val k = 0 := he k
        have hd' : s.d = 0 := hd
        have b0 : ∀ i : Fin 11, bit 0 i = 0 := by decide +kernel
        simpa only [Row.val,hd',b0,add_zero] using h'
      rw [read_apply,read_apply,read_apply,← sum_add_distrib,← sum_add_distrib]
      simp only [← add_mul,hh,zero_mul,sum_const_zero]
    have first : Probe s.a p.w = y i := by rw [← hy,read_prod ha,dual_read]
    have second : Probe s.b p.w = z i := by rw [← hz,read_prod hb,dual_read]
    have third : Probe s.c p.w = t i := by rw [← ht,read_prod hc,dual_read]
    rw [first,second,third] at g
    exact g
  have bad := congrArg p.v e
  rw [map_add,map_add,ey,ez,et,twice,zero_add,map_zero] at bad
  exact one_ne_zero bad

set_option maxHeartbeats 3000000

theorem block1 {p : Pair} (h : Block.Both ⟨4,6,12,14⟩ p) : False :=
  reciprocal (r := [
     ⟨4,2,6,0⟩,
     ⟨8,6,14,0⟩,
     ⟨16,14,30,0⟩,
     ⟨32,30,62,0⟩,
     ⟨64,62,126,0⟩,
     ⟨128,126,254,0⟩,
     ⟨256,254,510,0⟩,
     ⟨512,510,1022,0⟩]) (by decide +kernel) h

theorem block8 {p : Pair} (h : Block.Both ⟨2,3,6,7⟩ p) : False :=
  reciprocal (r := [
     ⟨2,1,3,0⟩,
     ⟨4,3,7,0⟩,
     ⟨8,7,15,0⟩,
     ⟨16,15,31,0⟩,
     ⟨32,31,63,0⟩,
     ⟨64,63,127,0⟩,
     ⟨128,127,255,0⟩,
     ⟨256,255,511,0⟩]) (by decide +kernel) h

theorem block15 {p : Pair} (h : Block.Both ⟨5,6,10,9⟩ p) : False :=
  reciprocal (r := [
     ⟨1,2,3,0⟩,
     ⟨2,6,4,0⟩,
     ⟨5,14,11,0⟩,
     ⟨10,30,20,0⟩,
     ⟨21,62,43,0⟩,
     ⟨42,126,84,0⟩,
     ⟨85,254,171,0⟩,
     ⟨170,510,340,0⟩]) (by decide +kernel) h

end ElevenBound
end

#print axioms ElevenBound.reciprocal
#print axioms ElevenBound.block1
#print axioms ElevenBound.block8
#print axioms ElevenBound.block15
