import EStrip
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


abbrev Two := F × F

def slots (P : Program) (i j : I) (y : B) : Two := (P.V i y,P.V j y)
def dot (s : Two) (a b : F) : F := s.1 * a + s.2 * b
def Full (s t : Two) := s ≠ (0,0) ∧ t ≠ (0,0) ∧ s ≠ t

theorem full {s t : Two} {a b c d : F}
    (e : dot s a b = 1) (f : dot t a b = 0) (_g : dot s c d = 0) (h : dot t c d = 1) :
    Full s t := by
  refine ⟨?_,?_,?_⟩
  · intro hs; simp [hs,dot] at e
  · intro ht; simp [ht,dot] at h
  · intro eq; rw [eq,f] at e; exact zero_ne_one e

theorem Full.erase {s t : Two} (hs : Full s t) {a b : F}
    (e : dot s a b = 0) (f : dot t a b = 0) : a = 0 ∧ b = 0 := by
  have h : ∀ u v : Two, u ≠ (0,0) → v ≠ (0,0) → u ≠ v →
      ∀ c d : F, dot u c d = 0 → dot v c d = 0 → c = 0 ∧ d = 0 := by decide +kernel
  exact h s t hs.1 hs.2.1 hs.2.2 a b e f

theorem Full.kernel {s : Two} {a b c d : F} (h : Full (a,b) (c,d))
    (e : dot s a b = 0) (f : dot s c d = 0) : s = (0,0) := by
  have hs : dot (a,b) s.1 s.2 = 0 := by simpa [dot,mul_comm] using e
  have ht : dot (c,d) s.1 s.2 = 0 := by simpa [dot,mul_comm] using f
  exact Prod.ext (h.erase hs ht).1 (h.erase hs ht).2

theorem Full.rows {s t : Two} {a b c d : F}
    (e : dot s a b = 1) (f : dot t a b = 0) (g : dot s c d = 0) (h : dot t c d = 1) :
    Full (a,b) (c,d) := by
  have r : ∀ i j k l : F, ∀ u v : Two,
      dot u i j = 1 → dot v i j = 0 → dot u k l = 0 → dot v k l = 1 →
      (i,j) ≠ ((0:F),(0:F)) ∧ (k,l) ≠ ((0:F),(0:F)) ∧ (i,j) ≠ (k,l) := by
    decide +kernel
  exact r a b c d s t e f g h

end ElevenBound
end

#print axioms ElevenBound.Full.erase
#print axioms ElevenBound.Full.kernel
#print axioms ElevenBound.Full.rows
