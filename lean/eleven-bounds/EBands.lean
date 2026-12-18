import EStrip
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


variable {P : Program}

theorem Fixed.low1 (h : Fixed P) {k} (hk : Tin k) (y : B) :
    prod (X 1) y k = (term P 1 k y + term P 7 k y) + (term P 3 k y + term P 5 k y) := by
  rw [h.strip (e:=8) (s:={1,7,3,5}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (low_check hk)]
  simp [term,add_assoc]

theorem Fixed.high8 (h : Fixed P) {k} (hk : Top k) (y : B) :
    prod (X 8) y k = (term P 8 k y + term P 14 k y) + (term P 10 k y + term P 12 k y) := by
  rw [h.strip (e:=1) (s:={8,14,10,12}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (high_check hk)]
  simp [term,add_assoc]

theorem Fixed.low6 (h : Fixed P) {k} (hk : Tin k) (y : B) :
    prod (X 6) y k = (term P 2 k y + term P 4 k y) + (term P 3 k y + term P 5 k y) := by
  rw [h.strip (e:=8) (s:={2,4,3,5}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (low_check hk)]
  simp [term,add_assoc]

theorem Fixed.high6 (h : Fixed P) {k} (hk : Top k) (y : B) :
    prod (X 6) y k = (term P 2 k y + term P 4 k y) + (term P 10 k y + term P 12 k y) := by
  rw [h.strip (e:=1) (s:={2,4,10,12}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (high_check hk)]
  simp [term,add_assoc]

theorem Fixed.low2 (h : Fixed P) {k} (hk : Tin k) (y : B) :
    prod (X 2) y k = rem P k y + (term P 7 k y + (term P 2 k y + term P 3 k y)) := by
  rw [h.strip (e:=8) (s:={0,6,7,2,3}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (low_check hk)]
  simp [term,rem,add_assoc]

theorem Fixed.high4 (h : Fixed P) {k} (hk : Top k) (y : B) :
    prod (X 4) y k = rem P k y + (term P 14 k y + (term P 4 k y + term P 12 k y)) := by
  rw [h.strip (e:=1) (s:={0,6,14,4,12}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k (high_check hk)]
  simp [term,rem,add_assoc]

end ElevenBound
end

#print axioms ElevenBound.Fixed.low1
#print axioms ElevenBound.Fixed.high8
#print axioms ElevenBound.Fixed.low6
#print axioms ElevenBound.Fixed.high6
#print axioms ElevenBound.Fixed.low2
#print axioms ElevenBound.Fixed.high4
