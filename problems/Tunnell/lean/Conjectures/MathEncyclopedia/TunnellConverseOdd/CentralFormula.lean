import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussDiscriminant
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralMagnitude

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Exact central values. For all squarefree n the ratio with the
untwisted value is the signed count difference squared, divided by
4 √n for odd n and by 2 √n for even n. The equality is in ℂ and
includes n = 1. No elliptic rank theorem enters this calculation.
-/

open Complex
open scoped Farey

variable {n : ℕ} {L L₁ : ℂ → ℂ}

theorem CurveAnalytic.central_trace [Fact (IsTunnellN n)]
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁)
    {k : OrderKind} (hm : OrderMatches k n) :
    (Real.sqrt (quadDisc n):ℂ) * L 1 =
      ((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * 2 * L₁ 1 := by
  have H := hL.central_gauss h₁ hm
  rw [discGauss_exact,discGauss_exact,show quadDisc 1 = 4 by decide,
    Nat.cast_ofNat,show Real.sqrt 4 = 2 by norm_num,ofReal_ofNat] at H
  apply mul_left_cancel₀ I_ne_zero
  linear_combination H

private theorem central_value_restricted [hn : Fact (IsTunnellN n)]
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    (Real.sqrt n:ℂ) * L 1 = (tunnellSquare n:ℂ) * L₁ 1 := by
  obtain ⟨k,hm⟩ := gross_order_exists hn.out
  have H := hL.central_trace h₁ hm
  have hd (h : n % 8 ≠ 3) : Real.sqrt (quadDisc n) = 2 * Real.sqrt n := by
    rw [quadDisc,ite_eq_right h,Nat.cast_mul,Real.sqrt_mul (by positivity)]
    norm_num
  cases k with
  | Rw =>
    change n % 8 = 3 at hm
    rw [tunnellSquare,ite_eq_left (Nat.odd_iff.mpr (by omega))]
    rw [grossTrace_Rw_diff hm,quadDisc,ite_eq_left hm] at H
    push_cast at H ⊢
    linear_combination H
  | Ri =>
    change n % 8 = 1 at hm
    rw [tunnellSquare,ite_eq_left (Nat.odd_iff.mpr (by omega))]
    rw [grossTrace_Ri_diff hm,hd (by omega)] at H
    push_cast at H ⊢
    linear_combination H / 2
  | Rs2 =>
    change n % 16 = 2 at hm
    rw [tunnellSquare,ite_eq_right (show ¬ Odd n by rw [Nat.odd_iff]; omega)]
    rw [grossTrace_Rs2_diff hm,hd (by omega)] at H
    push_cast at H ⊢
    linear_combination H / 2
  | Rs10 =>
    change n % 16 = 10 at hm
    rw [tunnellSquare,ite_eq_right (show ¬ Odd n by rw [Nat.odd_iff]; omega)]
    rw [grossTrace_Rs10_diff hm,hd (by omega)] at H
    push_cast at H ⊢
    linear_combination H / 2

theorem CurveAnalytic.central_value (hs : Squarefree n)
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    (Real.sqrt n:ℂ) * L 1 = (tunnellSquare n:ℂ) * L₁ 1 := by
  rcases squarefree_mod_eight hs with h|h
  · let _ : Fact (IsTunnellN n) := ⟨h⟩
    exact central_value_restricted hL h₁
  · rw [(centralZero_iff hL).mp (centralZero_automatic hs h),
      (tunnellCounts_automatic h).square_zero,ofReal_zero,mul_zero,zero_mul]

theorem CurveAnalytic.central_value_odd (hs : Squarefree n) (ho : Odd n)
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    4 * (Real.sqrt n:ℂ) * L 1 = (tunnellOddDiff n : ℂ)^2 * L₁ 1 := by
  have H := hL.central_value hs h₁
  rw [tunnellSquare,ite_eq_left ho] at H
  push_cast at H
  linear_combination 4 * H

theorem CurveAnalytic.central_value_even (hs : Squarefree n) (he : Even n)
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    2 * (Real.sqrt n:ℂ) * L 1 = (tunnellEvenDiff n : ℂ)^2 * L₁ 1 := by
  have H := hL.central_value hs h₁
  rw [tunnellSquare,ite_eq_right (show ¬ Odd n from fun h => Nat.not_even_iff_odd.mpr h he)] at H
  push_cast at H
  linear_combination 2 * H

end Conjectures.MathEncyclopedia.TunnellConverseOdd
