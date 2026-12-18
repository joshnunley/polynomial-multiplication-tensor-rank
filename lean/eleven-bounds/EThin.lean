import ERows
noncomputable section
namespace ElevenBound
open ShortProducts TightImages TightTables Finset
open scoped Classical


set_option maxHeartbeats 3000000

theorem block2 {p : Pair} (h : Block.Both ⟨1,5,9,13⟩ p) : False :=
  thin (i := 0) (a := 175) (r := [
      ⟨0,0,0,0⟩,
      ⟨256,341,292,370⟩,
      ⟨768,1023,877,919⟩,
      ⟨1792,341,0,1628⟩,
      ⟨1792,1023,292,1483⟩,
      ⟨512,1023,585,919⟩,
      ⟨1280,341,585,1628⟩,
      ⟨1536,341,877,1209⟩,
      ⟨256,0,0,0⟩,
      ⟨512,0,0,0⟩,
      ⟨1024,0,0,0⟩]) (by decide +kernel) (by decide +kernel) h

theorem block3 {p : Pair} (h : Block.Both ⟨3,7,11,15⟩ p) : False :=
  thin (i := 0) (a := 287) (r := [
      ⟨0,0,0,0⟩,
      ⟨511,438,467,409⟩,
      ⟨512,731,628,682⟩,
      ⟨1536,0,1338,819⟩,
      ⟨512,438,935,0⟩,
      ⟨1535,731,1693,409⟩,
      ⟨2047,438,1338,819⟩,
      ⟨0,877,628,409⟩,
      ⟨1024,731,1257,819⟩,
      ⟨512,0,0,0⟩,
      ⟨1024,0,0,0⟩]) (by decide +kernel) (by decide +kernel) h

theorem block4 {p : Pair} (h : Block.Both ⟨8,9,10,11⟩ p) : False :=
  thin (i := 3) (a := 1960) (r := [
      ⟨1,0,0,0⟩,
      ⟨2,0,0,0⟩,
      ⟨4,0,0,0⟩,
      ⟨0,0,0,0⟩,
      ⟨4,877,682,467⟩,
      ⟨1,292,682,935⟩,
      ⟨6,1755,0,1693⟩,
      ⟨4,1462,0,1338⟩,
      ⟨5,0,682,935⟩,
      ⟨7,1170,0,1693⟩,
      ⟨2,585,682,1257⟩]) (by decide +kernel) (by decide +kernel) h

theorem block5 {p : Pair} (h : Block.Both ⟨2,7,8,13⟩ p) : False :=
  thin (i := 3) (a := 280) (r := [
      ⟨1,0,0,0⟩,
      ⟨0,0,2,0⟩,
      ⟨0,0,4,0⟩,
      ⟨0,0,0,0⟩,
      ⟨513,877,6,370⟩,
      ⟨513,438,0,919⟩,
      ⟨1025,877,2,1838⟩,
      ⟨1025,731,6,1628⟩,
      ⟨1025,438,6,1209⟩,
      ⟨512,0,0,0⟩,
      ⟨1024,0,0,0⟩]) (by decide +kernel) (by decide +kernel) h

theorem block7 {p : Pair} (h : Block.Both ⟨8,11,13,14⟩ p) : False :=
  thin (i := 0) (a := 0) (r := [
      ⟨1,0,0,0⟩,
      ⟨2,0,0,0⟩,
      ⟨4,0,0,0⟩,
      ⟨2,1338,1628,876⟩,
      ⟨7,628,1209,1754⟩,
      ⟨7,467,1838,1754⟩,
      ⟨7,1693,0,1754⟩,
      ⟨6,0,1628,1754⟩,
      ⟨5,1338,741,1754⟩,
      ⟨3,1870,919,1754⟩,
      ⟨5,1693,1838,1462⟩]) (by decide +kernel) (by decide +kernel) h

theorem block9 {p : Pair} (h : Block.Both ⟨9,11,13,15⟩ p) : False :=
  thin (i := 0) (a := 0) (r := [
      ⟨1170,1693,919,409⟩,
      ⟨1462,935,1209,682⟩,
      ⟨1170,1870,370,682⟩,
      ⟨585,0,370,819⟩,
      ⟨2047,1693,370,0⟩,
      ⟨2047,1338,741,0⟩,
      ⟨2047,628,1483,0⟩,
      ⟨877,628,0,409⟩,
      ⟨585,628,919,682⟩,
      ⟨877,1257,1838,682⟩,
      ⟨1462,1870,1483,819⟩]) (by decide +kernel) (by decide +kernel) h

theorem block10 {p : Pair} (h : Block.Both ⟨1,4,11,14⟩ p) : False :=
  thin (i := 2) (a := 196) (r := [
      ⟨0,1,0,0⟩,
      ⟨0,2,0,0⟩,
      ⟨0,0,0,0⟩,
      ⟨1792,1,467,1754⟩,
      ⟨1536,1,935,1462⟩,
      ⟨1024,2,1870,876⟩,
      ⟨0,3,1693,1754⟩,
      ⟨1792,1,1257,876⟩,
      ⟨256,0,0,0⟩,
      ⟨512,0,0,0⟩,
      ⟨1024,0,0,0⟩]) (by decide +kernel) (by decide +kernel) h

theorem block12 {p : Pair} (h : Block.Both ⟨12,13,14,15⟩ p) : False :=
  thin (i := 2) (a := 1988) (r := [
      ⟨1,0,0,0⟩,
      ⟨2,0,0,0⟩,
      ⟨0,0,0,0⟩,
      ⟨2047,370,1462,819⟩,
      ⟨0,741,876,409⟩,
      ⟨2,1483,1754,819⟩,
      ⟨2044,919,1462,409⟩,
      ⟨2,1628,1754,0⟩,
      ⟨2044,1483,0,819⟩,
      ⟨2045,741,1462,682⟩,
      ⟨2046,1209,1754,409⟩]) (by decide +kernel) (by decide +kernel) h

theorem block14 {p : Pair} (h : Block.Both ⟨1,7,11,13⟩ p) : False :=
  thin (i := 0) (a := 0) (r := [
      ⟨1280,877,935,1483⟩,
      ⟨1536,731,1870,919⟩,
      ⟨1280,731,1338,741⟩,
      ⟨768,731,467,0⟩,
      ⟨1792,731,0,1483⟩,
      ⟨1792,731,935,1628⟩,
      ⟨1792,731,1257,370⟩,
      ⟨512,438,467,741⟩,
      ⟨256,0,0,0⟩,
      ⟨512,0,0,0⟩,
      ⟨1024,0,0,0⟩]) (by decide +kernel) (by decide +kernel) h

end ElevenBound
end

#print axioms ElevenBound.block2
#print axioms ElevenBound.block3
#print axioms ElevenBound.block4
#print axioms ElevenBound.block5
#print axioms ElevenBound.block7
#print axioms ElevenBound.block9
#print axioms ElevenBound.block10
#print axioms ElevenBound.block12
#print axioms ElevenBound.block14
