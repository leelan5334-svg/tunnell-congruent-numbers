import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussProduct

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The three possible factors at 2 and the sign from the odd modulus.
For even n the two local signs may both be negative.
-/

open Complex Real Filter Topology
namespace Phase

lemma weighted_one : weighted 1 (fun _ => 1) = 1 := by
  simp [weighted]

lemma weighted_four : weighted 4 (fun j => ZMod.χ₄ j) = I * (Real.sqrt 4:ℂ) := by
  have h : root 4 = I := by
    rw [root,Nat.cast_ofNat,show 2 * (π:ℂ) * I / 4 = π/2*I by ring,Complex.exp_pi_div_two_mul_I]
  unfold weighted
  rw [h]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num [ZMod.χ₄_int_eq_if_mod_four]
  ring

private lemma root_eight : root 8 = ((Real.sqrt 2:ℂ)/2) * (1+I) := by
  rw [root,Nat.cast_ofNat,show 2 * (π:ℂ) * I / 8 = π/4*I by ring,Complex.exp_mul_I,
    ← ofReal_ofNat,← ofReal_div,← ofReal_cos,← ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four]
  push_cast
  ring

lemma weighted_eight : weighted 8 (fun j => ZMod.χ₈' j) = I * (Real.sqrt 8:ℂ) := by
  have hs : root 8 ^ 2 = I := by
    rw [root,← Complex.exp_nat_mul]
    norm_num
    rw [show 2 * (2 * (π:ℂ) * I / 8) = π/2*I by ring,Complex.exp_pi_div_two_mul_I]
  have h₃ : root 8 ^ 3 = I * root 8 := by rw [pow_succ,hs]
  have h₅ : root 8 ^ 5 = -root 8 := by
    rw [show 5 = 2+3 by rfl,pow_add,hs,h₃,← mul_assoc,I_mul_I,neg_one_mul]
  have h₇ : root 8 ^ 7 = -(I*root 8) := by
    rw [show 7 = 2+5 by rfl,pow_add,hs,h₅,mul_neg]
  have h₈ : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 4*2 by norm_num,Real.sqrt_mul (by norm_num)]
    norm_num
  unfold weighted
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num [ZMod.χ₈'_int_eq_if_mod_eight]
  rw [h₃,h₅,h₇,h₈,root_eight]
  push_cast
  linear_combination (Real.sqrt 2:ℂ) * I_sq

variable {n : ℕ}

lemma odd_mod_four (hn : IsTunnellN n) (h : n % 8 ≠ 3) : oddPart n % 4 = 1 := by
  have hres := hn.2
  unfold oddPart
  split_ifs <;> omega

lemma two_sign (hn : IsTunnellN n) :
    twoChar n (oddPart n) * jacobiSym (twoPart n) (oddPart n) = 1 := by
  have ho := oddPart_odd hn
  have hg : Int.gcd 2 (oddPart n) = 1 := Nat.coprime_two_left.mpr ho
  have hs := jacobiSym.sq_one' hg
  by_cases h3 : n % 8 = 3
  · simp [twoChar,twoPart,h3]
  have h₄ := ZMod.χ₄_nat_one_mod_four (odd_mod_four hn h3)
  rw [twoChar,twoPart,ite_eq_right h3,ite_eq_right h3]
  split_ifs
  · rw [Int.cast_natCast,h₄,show ((4:ℕ):ℤ) = 2^2 by rfl,hs,one_mul]
  · rw [ZMod.χ₈'_int_eq_χ₄_mul_χ₈,Int.cast_natCast,Int.cast_natCast,h₄,one_mul,
      ← jacobiSym.at_two ho,show ((8:ℕ):ℤ) = 2*2^2 by rfl,jacobiSym.mul_left,
      hs,mul_one,← sq,jacobiSym.sq_one hg]

lemma disc_product (hn : IsTunnellN n) (a b : ℤ) :
    discChar n (oddPart n*a + twoPart n*b) =
      twoChar n a * jacobiSym b (oddPart n) := by
  have h₁ : (oddPart n:ℤ)*a + twoPart n*b ≡ oddPart n*a [ZMOD (twoPart n:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-b,by ring⟩
  have h₂ : (oddPart n:ℤ)*a + twoPart n*b ≡ twoPart n*b [ZMOD (oddPart n:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-a,by ring⟩
  rw [discChar,twoChar_congr h₁,jacobiSym.mod_left' h₂,twoChar_mul,jacobiSym.mul_left]
  linear_combination twoChar n a * jacobiSym b (oddPart n) * two_sign hn

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
