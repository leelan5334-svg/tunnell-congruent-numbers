import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridFactors
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GridSites

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The bijection between primitive terms and positive integral matrices.
The divisor e is recovered as gcd(B,d), including when m and d share primes.
-/

namespace Farey

def encode (n : ℕ) (x : Block) : Coords :=
  ⟨32*x.c,x.e*x.b,x.e*x.f,twoPart n*x.a⟩

def decode (n : ℕ) (d : Coords) : Block :=
  let e := Nat.gcd d.B (oddPart n)
  ⟨e,d.V/twoPart n,d.B/e,d.C/32,d.U/e⟩

variable {k : OrderKind} {n m : ℕ} [hn : Fact (IsTunnellN n)] {x : Block} {d : Coords}

lemma encode_norm_iff (h : OrderMatches k n) (he : x.e ∣ oddPart n) :
    (encode n x).C*(encode n x).U + (encode n x).B*(encode n x).V = m*quadDisc n ↔
      x.a*x.b + kScale k*(x.c*x.f) = m*(oddPart n/x.e) := by
  have hd : m*quadDisc n = (twoPart n*x.e)*(m*(oddPart n/x.e)) := by
    rw [quadDisc_eq_twoPart_mul hn.out]
    symm
    linear_combination (m*twoPart n)*(Nat.mul_div_cancel' he)
  have hleft : (encode n x).C*(encode n x).U + (encode n x).B*(encode n x).V =
      (twoPart n*x.e)*(x.a*x.b+kScale k*(x.c*x.f)) := by
    simp only [encode,← scale_twoPart h]
    ring
  rw [hleft,hd]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (twoPart_pos n) (pos_of_dvd_oddPart he)),
    fun h' => congrArg _ h'⟩

lemma encode_good (h : OrderMatches k n) (hx : x.Primitive k n m) :
    (encode n x).Good (m*quadDisc n) := by
  have he := pos_of_dvd_oddPart hx.divisor
  have ho := (odd_of_dvd_oddPart hx.divisor).mul hx.odd_b
  refine ⟨Nat.mul_pos (by decide) hx.pc,Nat.mul_pos he hx.pb,Nat.mul_pos he hx.pf,
    Nat.mul_pos (twoPart_pos n) hx.pa,dvd_mul_right _ _,?_,(encode_norm_iff h hx.divisor).mpr hx.eqn⟩
  have h₂ : Nat.Coprime 32 (x.e*x.b) := (Nat.coprime_two_left.mpr ho).pow_left 5
  exact h₂.mul_left (hx.ce.mul_right hx.bc.symm)

lemma decode_encode (hx : x.Primitive k n m) : decode n (encode n x) = x := by
  have he := pos_of_dvd_oddPart hx.divisor
  have hg : (x.e*x.b).gcd (oddPart n) = x.e := by
    calc
      _ = (x.e*x.b).gcd (x.e*(oddPart n/x.e)) := by rw [Nat.mul_div_cancel' hx.divisor]
      _ = _ := by rw [Nat.gcd_mul_left,hx.bq.gcd_eq_one,mul_one]
  simp only [decode,encode,hg,Nat.mul_div_cancel_left _ he,
    Nat.mul_div_cancel_left _ (twoPart_pos n),Nat.mul_div_cancel_left _ (by decide : 0 < 32)]

lemma decode_U (hd : d.Good (m*quadDisc n)) : d.B.gcd (oddPart n) ∣ d.U := by
  obtain ⟨hb,he⟩ := Nat.gcd_dvd d.B (oddPart n)
  have hj := Nat.Coprime.of_dvd_left hb hd.cop.symm
  apply hj.dvd_of_dvd_mul_left
  rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hb d.V),hd.norm]
  exact dvd_mul_of_dvd_right (dvd_quadDisc_of_dvd_oddPart he) m

lemma decode_V (hd : d.Good (m*quadDisc n)) : twoPart n ∣ d.V := by
  have hc := (twoPart_dvd_eight n).trans ((by decide : 8 ∣ 32).trans hd.level)
  have hj := Nat.Coprime.of_dvd_left hc hd.cop
  apply hj.dvd_of_dvd_mul_left
  rw [Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hc d.U),hd.norm,quadDisc_eq_twoPart_mul hn.out]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma encode_decode (hd : d.Good (m*quadDisc n)) : encode n (decode n d) = d := by
  simp only [decode,encode,Nat.mul_div_cancel' hd.level,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d.B (oddPart n)),
    Nat.mul_div_cancel' (decode_U hd),Nat.mul_div_cancel' (decode_V hd)]

lemma decode_primitive (h : OrderMatches k n) (hd : d.Good (m*quadDisc n)) :
    (decode n d).Primitive k n m := by
  let y := decode n d
  have hy : (encode n y).Good (m*quadDisc n) := by rw [show encode n y = d from encode_decode hd]; exact hd
  have he : y.e ∣ oddPart n := Nat.gcd_dvd_right _ _
  have hc : (32*y.c).Coprime (y.e*y.b) := hy.cop
  obtain ⟨h32,hc⟩ := Nat.coprime_mul_iff_left.mp hc
  obtain ⟨hce,hcb⟩ := Nat.coprime_mul_iff_right.mp hc
  have hodd := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 32) h32)
  have hval : y.Valid k n m :=
    ⟨he,Nat.pos_of_mul_pos_left hy.Vpos,Nat.pos_of_mul_pos_left hy.Bpos,
      Nat.pos_of_mul_pos_left hy.Cpos,Nat.pos_of_mul_pos_left hy.Upos,(encode_norm_iff h he).mp hy.norm⟩
  exact ⟨hval,hcb.symm,hce,Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd.Bpos),
    (Nat.odd_mul.mp hodd).2⟩

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
