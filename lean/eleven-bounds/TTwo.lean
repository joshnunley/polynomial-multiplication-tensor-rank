import TSeparate
noncomputable section
namespace Pencil
open ShortProducts Finset Module Polynomial
open scoped Classical


variable {D : Circuit} (G : Arrangement D)

theorem Arrangement.two_bad (p : Test (G.x 0) (G.x 2)) (q : Test (G.x 1) (G.x 2)) :
    False := by
  obtain ⟨y,hy,no⟩ := G.survives
  unfold zeroOn at no
  push Not at no
  obtain ⟨a,ha,hne⟩ := no
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (G.spare.erase a).card = 1 by
    rw [card_erase_of_mem ha,G.count])
  have split (x : B) {s : A} (t : Test s (G.x 2)) :
      t.error G x = D.v a x • t.diff D a + D.v b x • t.diff D b := by
    rw [Test.error,← add_sum_erase _ _ ha,hb,sum_singleton]
  obtain ⟨e,f⟩ := G.mem_pair.mp hy
  have he := p.error_zero e
  have hf := q.error_zero f
  rw [split] at he hf
  obtain ⟨z,h1,h2⟩ := p.apart q (by decide) (by decide) (by decide)
  obtain ⟨t,h3,_⟩ := q.apart p (by decide) (by decide) (by decide)
  rw [split] at h1 h2 h3
  exact incompatible hne he hf ⟨_,_,h1,h2⟩ ⟨_,_,h3⟩

end Pencil
end

#print axioms Pencil.Arrangement.two_bad
