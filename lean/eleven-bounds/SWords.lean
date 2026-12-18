import SCheck
noncomputable section
namespace Six
open ShortProducts Finset Module
open scoped Classical


variable {d e k d' e' : ℕ} {A B : List Col} {U : Submodule F (V d)}

def splitAt (d x : ℕ) : Col := (x % 2^d,x >>> d)
def vec (d e x : ℕ) := pair d e (splitAt d x)

@[simp] theorem vec_zero (d e : ℕ) : vec d e 0 = 0 := by simp [vec,splitAt]
theorem vec_xor (d e x y : ℕ) : vec d e (x ^^^ y) = vec d e x + vec d e y := by
  have h (z : ℕ) : read d (z % 2^d) = read d z := by
    funext j
    simp [read,bit,Nat.testBit_mod_two_pow,j.isLt]
  simp only [vec,splitAt,pair,h,Nat.shiftRight_xor_distrib,read_xor]
  rfl

def piece (x i u : ℕ) : ℕ := if x.testBit i then u else 0

theorem vec_piece (x i z : ℕ) : vec d e (piece x i z) = bit x i • vec d e z := by
  unfold bit piece
  cases x.testBit i <;> simp

structure Row where
  mask : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d3 : ℕ
  f : ℕ
  g : ℕ

def Row.code (r : Row) (x : ℕ) : ℕ :=
  piece x 0 r.a ^^^ piece x 1 r.b ^^^ piece x 2 r.c ^^^
  piece x 3 r.d3 ^^^ piece x 4 r.f ^^^ piece x 5 r.g

def Row.linear (d e : ℕ) (r : Row) : V 6 →ₗ[F] Plane d e where
  toFun u := u 0 • vec d e r.a + u 1 • vec d e r.b + u 2 • vec d e r.c +
    u 3 • vec d e r.d3 + u 4 • vec d e r.f + u 5 • vec d e r.g
  map_add' x y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]

theorem Row.correct (r : Row) (x : ℕ) : vec d e (r.code x) = r.linear d e (read 6 x) := by
  simp only [code,vec_xor,vec_piece]; rfl

abbrev Sq := Mat 6 6

def takeRows (mask : ℕ) : Sq →ₗ[F] V 6 where
  toFun M j := ∑ i : Fin 6, bit mask i.val * M i j
  map_add' x y := by funext j; simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def send (d e : ℕ) : List Row → Sq →ₗ[F] Plane d e
  | [] => 0
  | r :: rs => (r.linear d e).comp (takeRows r.mask) + send d e rs

def outer (u v : V 6) : Sq := fun i j => u i * v j

theorem take_outer (mask : ℕ) (u v : V 6) : takeRows mask (outer u v) = dot mask u • v := by
  funext j
  simp [takeRows,dot,outer,sum_mul,mul_assoc]

def pool (v : ℕ) : List Row → List ℕ
  | [] => [0]
  | r :: rs =>
    let t := pool v rs
    let z := r.code v
    t ++ t.map (fun x => z ^^^ x)

def atoms (d : ℕ) (rs : List Row) : List Col :=
  (List.range 64).flatMap fun v => (pool v rs).map (splitAt d)

theorem in_pool (u : V 6) (v : ℕ) (rs : List Row) :
    ∃ x ∈ pool v rs, send d e rs (outer u (read 6 v)) = vec d e x := by
  induction rs with
  | nil => exact ⟨0,by simp [pool],by simp [send]⟩
  | cons r rs ih =>
    obtain ⟨x,hx,g⟩ := ih
    rw [send,LinearMap.add_apply,LinearMap.comp_apply,take_outer,g,pool]
    rcases ElevenBound.bit_cases (dot r.mask u) with z|z
    · exact ⟨x,List.mem_append_left _ hx,by rw [z,zero_smul,map_zero,zero_add]⟩
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩),
      by rw [z,one_smul,vec_xor,Row.correct]⟩

theorem in_atoms (u v : V 6) (rs : List Row) :
    ∃ a ∈ atoms d rs, send d e rs (outer u v) = pair d e a := by
  obtain ⟨i,hi,rfl⟩ := read_surjective v
  obtain ⟨x,hx,g⟩ := in_pool (d:=d) (e:=e) u i rs
  exact ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨x,hx,rfl⟩⟩,g⟩

end Six
end

#print axioms Six.vec_xor
#print axioms Six.Row.correct
#print axioms Six.in_atoms
