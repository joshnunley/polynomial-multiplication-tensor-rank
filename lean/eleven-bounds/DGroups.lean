import DExpand
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open Pencil (pack pack_coeff pack_apply pack_inj pack_nz)
variable {m n : ℕ}
variable (D : Formula m n)

def Formula.group (d : Map m n) := univ.filter fun i => D.delta i ∈ line d

theorem Formula.parts (S : Finset I) (x : Vec F (m+1)) (y : Vec F (n+1)) :
    D.part S x y + D.part Sᶜ x y = pack x * pack y := by
  rw [D.law]
  exact sum_add_sum_compl S (fun i => (D.u i x * D.v i y) • D.w i)

variable {d e f : Map m n}

theorem Formula.inside {i : I} (h : i ∈ D.group d) : D.delta i ∈ line d :=
  (mem_filter.mp h).2

theorem Formula.outside (s : Split D.delta d e f) {i : I} (h : i ∈ (D.group d)ᶜ) :
    D.delta i ∈ line e ⊔ line f :=
  (s i).resolve_left (fun g => mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,g⟩))

theorem Formula.separate (p : Frame d e f) (s : Split D.delta d e f) (k : ℕ) :
    D.rowSum (D.group d) k = 0 := by
  apply p.direct (v := D.rowSum (D.group d)ᶜ k)
  · exact (line d).sum_mem (fun i hi => (line d).smul_mem _ (D.inside hi))
  · let U := (line e ⊔ line f : Submodule F (Map m n))
    exact U.sum_mem (fun i hi => U.smul_mem _ (D.outside s hi))
  · exact (sum_add_sum_compl (D.group d) (fun i => D.row k i • D.delta i)).trans (D.relation k)

theorem Formula.shift (p : Frame d e f) (s : Split D.delta d e f) (x : Vec F m) (y : Vec F n) :
    D.part (D.group d) (up x) (base y) = D.part (D.group d) (base x) (up y) := by
  ext k
  apply sub_eq_zero.mp
  rw [← D.diff,D.separate p s]
  rfl

theorem Formula.kill (S : Finset I) (Y : Submodule F (Vec F n))
    (h : ∀ i ∈ S, ∀ y ∈ Y, D.delta i y = 0)
    {t : Vec F (m+1)} {q : ℕ} (ht : pack t = cubic q) (hq : q+3 < m)
    {z : Vec F (n+1)} (hz : z ∈ expand Y) : D.part S t z = 0 := by
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  have g (w : Vec F (n+1)) (hw : ∀ i ∈ S, D.u i t * D.v i w = 0) : D.part S t w = 0 :=
    sum_eq_zero fun i hi => by rw [hw i hi,zero_smul]
  rw [g _ (fun i hi => D.kill_base i (h i hi x hx) ht hq.le),
    g _ (fun i hi => D.kill_up i (h i hi y hy) ht hq),zero_add]

theorem Formula.left {t : Vec F (m+1)} {q : ℕ} (ht : pack t = cubic q) (hq : q+3 < m)
    {z : Vec F (n+1)} (hz : z ∈ expand d.ker) : D.part (D.group d) t z = 0 := by
  apply D.kill _ _ _ ht hq hz
  intro i hi y hy
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp (D.inside hi)
  rw [← h,LinearMap.smul_apply,show d y = 0 from hy,smul_zero]

theorem Formula.right (s : Split D.delta d e f) {t : Vec F (m+1)} {q : ℕ}
    (ht : pack t = cubic q) (hq : q+3 < m) {z : Vec F (n+1)} (hz : z ∈ expand (e.ker ⊓ f.ker)) :
    D.part (D.group d) t z = cubic q * pack z := by
  have h : D.part (D.group d)ᶜ t z = 0 := by
    apply D.kill _ _ _ ht hq hz
    intro i hi y hy
    obtain ⟨u,hu,v,hv,g⟩ := Submodule.mem_sup.mp (D.outside s hi)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [← g,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      show e y = 0 from hy.1,show f y = 0 from hy.2,smul_zero,smul_zero,zero_add]
  simpa only [h,add_zero,ht] using D.parts (D.group d) t z

end Disp
end

#print axioms Disp.Formula.shift
#print axioms Disp.Formula.kill
#print axioms Disp.Formula.left
#print axioms Disp.Formula.right
