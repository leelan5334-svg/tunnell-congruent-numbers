import Conjectures.MathEncyclopedia.TunnellConverseOdd.GenusTheory
import Mathlib.RingTheory.PowerSeries.Expand

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Fourier data of the weight-one genus series. The zero coefficient has a
second contribution precisely for odd fundamental discriminant. All other
coefficients are the convolution of the two Kronecker symbols. This file
does not assume a transformation law for the series.
-/

noncomputable def w1Mass (n : ℕ) [Fact (IsTunnellN n)] : ℚ :=
  (Nat.card (ClassGroup (QuadRing n)) : ℚ) / quadUnitsCard n

def W1Trivial (n e : ℕ) : Prop := e = 1 ∨ n % 8 = 3 ∧ e = oddPart n

open scoped Classical

noncomputable def w1Constant (n e : ℕ) [Fact (IsTunnellN n)] : ℚ :=
  if W1Trivial n e then w1Mass n else 0

noncomputable def w1Coeff (n e : ℕ) [Fact (IsTunnellN n)] (m : ℕ) : ℚ :=
  if m = 0 then w1Constant n e else (rDivisor (quadDisc n) (signedOdd e) m : ℚ)

noncomputable def w1Series (n e : ℕ) [Fact (IsTunnellN n)] : PowerSeries ℚ :=
  PowerSeries.mk (w1Coeff n e)

section Coefficients

variable {n : ℕ} [hn : Fact (IsTunnellN n)] {e m : ℕ}

lemma w1Coeff_zero (n e : ℕ) [Fact (IsTunnellN n)] : w1Coeff n e 0 = w1Constant n e :=
  ite_eq_left rfl

lemma w1Coeff_pos (n e : ℕ) [Fact (IsTunnellN n)] (hm : 0 < m) :
    w1Coeff n e m = (rDivisor (quadDisc n) (signedOdd e) m : ℚ) :=
  ite_eq_right hm.ne'

lemma w1Series_coeff (n e m : ℕ) [Fact (IsTunnellN n)] :
    PowerSeries.coeff m (w1Series n e) = w1Coeff n e m := PowerSeries.coeff_mk _ _

lemma w1_genus_trivial (he : e ∣ oddPart n) :
    genusChar n e he = 1 ↔ W1Trivial n e := by
  constructor
  · intro h
    by_contra ht
    have hep := Nat.pos_of_dvd_of_pos he (oddPart_pos hn.out)
    have hel := Nat.le_of_dvd (oddPart_pos hn.out) he
    unfold W1Trivial at ht
    obtain ⟨C,hC⟩ := exists_genusChar_eq_neg_one he (by omega) (by omega)
    rw [h] at hC
    exact (by decide : (1 : ℤˣ) ≠ -1) hC
  · rintro (rfl | ⟨h,rfl⟩)
    · exact genusChar_one_eq_one
    · have h' := genusChar_div_eq_of_mod_three (n := n) h (one_dvd _)
      simpa only [Nat.div_one,genusChar_one_eq_one] using h'

lemma w1_character_sum_zero (he : e ∣ oddPart n) (ht : ¬ W1Trivial n e) :
    ∑ C : ClassGroup (QuadRing n), ((genusChar n e he C : ℤˣ) : ℤ) = 0 := by
  have hep := Nat.pos_of_dvd_of_pos he (oddPart_pos hn.out)
  have hel := Nat.le_of_dvd (oddPart_pos hn.out) he
  unfold W1Trivial at ht
  obtain ⟨B,hB⟩ := exists_genusChar_eq_neg_one he (by omega) (by omega)
  have h := Equiv.sum_comp (Equiv.mulRight B) (fun C => ((genusChar n e he C : ℤˣ) : ℤ))
  simp only [Equiv.coe_mulRight,map_mul,hB,Units.val_neg,
    mul_neg,mul_one,Finset.sum_neg_distrib] at h
  omega

theorem w1Constant_eq_character_sum (he : e ∣ oddPart n) :
    w1Constant n e =
      (∑ C : ClassGroup (QuadRing n), (((genusChar n e he C : ℤˣ) : ℤ) : ℚ)) / quadUnitsCard n := by
  by_cases ht : W1Trivial n e
  · rw [w1Constant,ite_eq_left ht,(w1_genus_trivial he).mpr ht]
    simp [w1Mass,Nat.card_eq_fintype_card]
  · rw [w1Constant,ite_eq_right ht,← Int.cast_sum,w1_character_sum_zero he ht,
      Int.cast_zero,zero_div]

lemma w1_trivial_coeff (he : e ∣ oddPart n) (ht : W1Trivial n e) (hm : 0 < m) :
    rDivisor (quadDisc n) (signedOdd e) m = rDivisor (quadDisc n) 1 m := by
  have h1 := sum_genusChar_ideals_eq_rDivisor (n := n) (one_dvd _) hm
  rw [genusChar_one_eq_one,show signedOdd 1 = 1 by decide] at h1
  rw [← sum_genusChar_ideals_eq_rDivisor he hm,(w1_genus_trivial he).mpr ht]
  exact h1

end Coefficients

end Conjectures.MathEncyclopedia.TunnellConverseOdd
