import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscCharacter
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GrossReindex

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Compare the two factors of each twisted divisor convolution with the
integer character. This includes integers not coprime to the discriminant.
-/

lemma kron_neg_four_eight {m : ℕ} (hm : m ≠ 0) :
    kron (-4) m = ZMod.χ₄ m ∧ kron (-8) m = ZMod.χ₈' m := by
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := even_iff_two_dvd.mp he
    have hu : u ≠ 0 := by intro hh; rw [hh,mul_zero] at hm; contradiction
    rw [kron_mul _ (by decide : (2:ℕ) ≠ 0) hu,kron_mul (-8) (by decide : (2:ℕ) ≠ 0) hu,
      kron_two,kron_two,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight,
      ite_eq_left (by omega : 2*u % 2 = 0),ite_eq_left (by omega : 2*u % 2 = 0)]
    norm_num [kronTwo]
  · rw [kron_of_odd _ ho,kron_of_odd _ ho,show (-4:ℤ) = -1 * 4 by decide,
      show (-8:ℤ) = -2 * 4 by decide,jacobiSym.mul_left,jacobiSym.mul_left,
      jacobiSym_four_eq_one ho,jacobiSym.at_neg_one ho,jacobiSym.at_neg_two ho]
    simp

section
variable {n : ℕ} [hn : Fact (IsTunnellN n)]

lemma kron_cofactor {m e : ℕ} (he : e ∣ oddPart n) (hm : m ≠ 0) :
    kron (-(quadDisc n : ℤ) / signedOdd e) m =
      twoChar n m * jacobiSym m (oddPart n / e) := by
  have hq := odd_of_dvd_oddPart (Nat.div_dvd_of_dvd he)
  rw [d2_eq_explicit he,twoChar]
  push_cast
  split_ifs
  · rw [kron_signedOdd_eq_jacobiSym hq hm,one_mul]
  · rw [kron_mul_left _ _ hm,kron_signedOdd_eq_jacobiSym hq hm,(kron_neg_four_eight hm).1]
  · rw [kron_mul_left _ _ hm,kron_signedOdd_eq_jacobiSym hq hm,(kron_neg_four_eight hm).2]

lemma discChar_kron (n : ℕ) [Fact (IsTunnellN n)] (m : ℕ) :
    kron (-(quadDisc n : ℤ)) m = discChar n m := by
  by_cases hm : m = 0
  · rw [hm,kron_zero,Nat.cast_zero,discChar_zero]
  have H := kron_cofactor (n := n) (one_dvd _) hm
  rw [show signedOdd 1 = 1 by decide,Int.ediv_one,Nat.div_one] at H
  exact H

lemma discChar_factor {e : ℕ} (he : e ∣ oddPart n) (a : ℤ) :
    discChar n a = twoChar n a * jacobiSym a e * jacobiSym a (oddPart n / e) := by
  have hd := (pos_of_dvd_oddPart (Nat.div_dvd_of_dvd he)).ne'
  rw [discChar,mul_assoc,← jacobiSym.mul_right' _ (pos_of_dvd_oddPart he).ne' hd,
    Nat.mul_div_cancel' he]

lemma rDivisor_at_prime (n : ℕ) [Fact (IsTunnellN n)] {p : ℕ} (hp : p.Prime) :
    rDivisor (quadDisc n) 1 p = 1 + discChar n p := by
  rw [rDivisor_one_as_sum,hp.divisors,Finset.sum_pair hp.ne_one.symm,
    kron_one,discChar_kron]

lemma rDivisor_at_one (n : ℕ) : rDivisor (quadDisc n) 1 1 = 1 := by
  simp [rDivisor_one_as_sum]

end

end Conjectures.MathEncyclopedia.TunnellConverseOdd
