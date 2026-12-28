import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussTwo
import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussSquarefree

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Exact phase of the primitive odd Gauss sum with the positive
exponential convention in the CM twist.
-/

open Complex Real Filter Topology
namespace Phase

lemma weighted_jacobi {m : ℕ} (hs : Squarefree m) (ho : Odd m) :
    weighted m (fun j => jacobiSym j m) =
      (if m % 4 = 1 then 1 else I) * (Real.sqrt m:ℂ) := by
  let _ : NeZero m := ⟨hs.ne_zero⟩
  rw [weighted_eq,← jacobi_gauss m hs ho]
  rfl

lemma disc_weighted (n : ℕ) [hn : Fact (IsTunnellN n)] :
    discGauss n = weighted (twoPart n) (twoChar n) *
      ((if oddPart n % 4 = 1 then 1 else I) * (Real.sqrt (oddPart n):ℂ)) := by
  have he : discGauss n = weighted (quadDisc n) (discChar n) := by
    rw [weighted_eq]
    rfl
  rw [he,quadDisc_eq_twoPart_mul hn.out,← weighted_jacobi (oddPart_squarefree hn.out)
    (oddPart_odd hn.out)]
  let _ : NeZero (twoPart n) := ⟨(twoPart_pos n).ne'⟩
  let _ : NeZero (oddPart n) := ⟨(oddPart_pos hn.out).ne'⟩
  apply weighted_product (twoPart_coprime hn.out) _ _ _ _ (disc_product hn.out)
  intro a b hab
  apply discChar_congr
  rwa [quadDisc_eq_twoPart_mul hn.out]

end Phase

theorem discGauss_exact (n : ℕ) [hn : Fact (IsTunnellN n)] :
    discGauss n = I * (Real.sqrt (quadDisc n):ℂ) := by
  rw [Phase.disc_weighted,quadDisc_eq_twoPart_mul hn.out,Nat.cast_mul,
    Real.sqrt_mul (by positivity),ofReal_mul]
  by_cases h3 : n % 8 = 3
  · have h4 : oddPart n % 4 ≠ 1 := by unfold oddPart; split_ifs <;> omega
    rw [ite_eq_right h4]
    rw [show twoChar n = fun _ => 1 by funext x; simp [twoChar,h3]]
    simp only [twoPart,ite_eq_left h3,Phase.weighted_one,Nat.cast_one,Real.sqrt_one,
      ofReal_one,one_mul]
  rw [ite_eq_left (Phase.odd_mod_four hn.out h3),one_mul]
  by_cases h1 : n % 8 = 1
  · rw [show twoChar n = fun j : ℤ => ZMod.χ₄ j by funext j; simp [twoChar,h1]]
    simp only [twoPart,ite_eq_right h3,ite_eq_left h1,Phase.weighted_four,
      Nat.cast_ofNat,mul_assoc]
  · rw [show twoChar n = fun j : ℤ => ZMod.χ₈' j by funext j; simp [twoChar,h3,h1]]
    simp only [twoPart,ite_eq_right h3,ite_eq_right h1,Phase.weighted_eight,
      Nat.cast_ofNat,mul_assoc]

end Conjectures.MathEncyclopedia.TunnellConverseOdd
