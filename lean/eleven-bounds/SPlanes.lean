import SCut
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


def members (m : ℕ) := (List.range 64).filter m.testBit

theorem mem_members {m u : ℕ} : u ∈ members m ↔ u < 64 ∧ m.testBit u := by
  simp [members]

structure Test where
  mask : ℕ
  height : ℕ
  rows : List Row
  sources : List ℕ
  tbl : ℕ
  side : ℕ

def Test.passes (c : Test) : Bool :=
  decide (0 < c.height ∧ c.height ≤ 11) && (members c.mask).all (vanish c.rows) &&
    reaches 7 11 c.rows c.sources && (atoms 7 c.rows).all (accept 7 c.height c.tbl c.side)

theorem Test.rule (c : Test) (z : c.passes) : Rule (members c.mask) 3 := by
  simp only [passes,Bool.and_eq_true] at z
  obtain ⟨⟨⟨he,hq⟩,hr⟩,ha⟩ := z
  have w := of_decide_eq_true he
  exact cut (k:=1) (by decide) hr w.2 (List.all_eq_true.mp hq) (verified w.1 (by omega) ha)

def Family (t : ℕ) (qs : List ℕ) : Prop := ∀ q ∈ qs, Rule (members q) t

theorem batch (cs : List Test) {qs : List ℕ}
    (ok : cs.all Test.passes) (eq : cs.map Test.mask = qs) : Family 3 qs := by
  intro q hq
  rw [← eq] at hq
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  exact c.rule (List.all_eq_true.mp ok c hc)

theorem Family.append {t : ℕ} {qs ps : List ℕ} (h : Family t qs) (g : Family t ps) :
    Family t (qs ++ ps) := by
  intro x hx
  rcases List.mem_append.mp hx with ha|ha
  · exact h x ha
  exact g x ha

end Six
end

#print axioms Six.Test.rule
#print axioms Six.batch
