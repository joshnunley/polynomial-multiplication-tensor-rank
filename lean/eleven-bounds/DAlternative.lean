import DComplement
noncomputable section
namespace Disp
open ShortProducts Finset Module Polynomial
open scoped Classical


open ExactShortProducts

theorem alternate_fourteen {m n : ℕ} (h : m+n=10) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    14 ∉ costs 3 (m+1) (n+1) := by
  intro r
  obtain ⟨D⟩ := from_scheme h r
  obtain ⟨d,e,f,p,s⟩ := D.frame h hm hn
  have w := p.narrow
  rw [dim_vec] at w
  exact D.no_split (by omega) p s

end Disp
end

#print axioms Disp.alternate_fourteen
