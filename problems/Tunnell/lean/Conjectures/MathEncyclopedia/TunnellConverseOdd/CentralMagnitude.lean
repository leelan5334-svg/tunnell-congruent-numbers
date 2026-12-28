import Conjectures.MathEncyclopedia.TunnellConverseOdd.PeriodNormalization
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralCriterion

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
An absolute central-value identity for squarefree congruent-number
twists, with the scale fixed by the same curve at n = 1. The Gauss
sum version also retains the complex phase. Neither statement uses
a rank conjecture.
-/

open Complex
open scoped Farey

noncomputable def tunnellSquare (n : ℕ) : ℝ :=
  if Odd n then (tunnellOddDiff n : ℝ)^2 / 4 else (tunnellEvenDiff n : ℝ)^2 / 2

lemma TunnellCounts.square_zero {n : ℕ} (h : TunnellCounts n) : tunnellSquare n = 0 := by
  unfold TunnellCounts at h
  unfold tunnellSquare
  split_ifs at h ⊢ <;> simp [h]

variable {n : ℕ} {L L₁ : ℂ → ℂ}

theorem CurveAnalytic.central_gauss [hn : Fact (IsTunnellN n)]
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁)
    {k : OrderKind} (hm : OrderMatches k n) :
    discGauss n * L 1 = ((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) *
      discGauss 1 * L₁ 1 := by
  rw [h₁.unique (hasProd_congruentCurve_fCongruentOdd squarefree_one odd_one)]
  have hs := hn.out.1
  by_cases he : Even n
  · obtain ⟨m,rfl,hs',ho⟩ := squarefree_even_factor hs he
    let _ : NeZero m := ⟨hs'.ne_zero⟩
    rw [hL.unique (hasProd_congruentCurve_fCongruentEven hs' ho)]
    exact Farey.central_gauss_formula hm _ (Farey.cmAverage_even hs' ho)
  · let _ : NeZero n := ⟨hs.ne_zero⟩
    have ho := Nat.not_even_iff_odd.mp he
    rw [hL.unique (hasProd_congruentCurve_fCongruentOdd hs ho)]
    exact Farey.central_gauss_formula hm _ (Farey.cmAverage_odd ho)

lemma norm_discGauss (n : ℕ) [Fact (IsTunnellN n)] :
    ‖discGauss n‖ = Real.sqrt (quadDisc n) :=
  DirichletCharacter.norm_gaussSum_stdAddChar (discDirichlet_primitive n)

theorem CurveAnalytic.central_trace_norm [Fact (IsTunnellN n)]
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁)
    {k : OrderKind} (hm : OrderMatches k n) :
    Real.sqrt (quadDisc n) * ‖L 1‖ =
      ‖((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ)‖ * 2 * ‖L₁ 1‖ := by
  have H := congrArg norm (hL.central_gauss h₁ hm)
  rw [norm_mul,norm_mul,norm_mul,norm_discGauss,norm_discGauss,
    show quadDisc 1 = 4 by decide] at H
  norm_num at H ⊢
  exact H

private theorem central_norm_restricted [hn : Fact (IsTunnellN n)]
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    Real.sqrt n * ‖L 1‖ = tunnellSquare n * ‖L₁ 1‖ := by
  obtain ⟨k,hm⟩ := gross_order_exists hn.out
  have H := hL.central_trace_norm h₁ hm
  have hd (h : n % 8 ≠ 3) : Real.sqrt (quadDisc n) = 2 * Real.sqrt n := by
    rw [quadDisc,ite_eq_right h,Nat.cast_mul,Real.sqrt_mul (by positivity)]
    norm_num
  cases k with
  | Rw =>
    change n % 8 = 3 at hm
    rw [tunnellSquare,ite_eq_left (Nat.odd_iff.mpr (by omega))]
    rw [grossTrace_Rw_diff hm,quadDisc,ite_eq_left hm] at H
    norm_num [norm_div,norm_pow,Complex.norm_intCast,sq_abs] at H
    linear_combination H
  | Ri =>
    change n % 8 = 1 at hm
    rw [tunnellSquare,ite_eq_left (Nat.odd_iff.mpr (by omega))]
    rw [grossTrace_Ri_diff hm,hd (by omega)] at H
    norm_num [norm_div,norm_pow,Complex.norm_intCast,sq_abs] at H
    linear_combination H / 2
  | Rs2 =>
    change n % 16 = 2 at hm
    rw [tunnellSquare,ite_eq_right (show ¬ Odd n by rw [Nat.odd_iff]; omega)]
    rw [grossTrace_Rs2_diff hm,hd (by omega)] at H
    norm_num [norm_div,norm_pow,Complex.norm_intCast,sq_abs] at H
    linear_combination H / 2
  | Rs10 =>
    change n % 16 = 10 at hm
    rw [tunnellSquare,ite_eq_right (show ¬ Odd n by rw [Nat.odd_iff]; omega)]
    rw [grossTrace_Rs10_diff hm,hd (by omega)] at H
    norm_num [norm_div,norm_pow,Complex.norm_intCast,sq_abs] at H
    linear_combination H / 2

theorem CurveAnalytic.central_norm (hs : Squarefree n)
    (hL : CurveAnalytic (congruentCurve n) L) (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    Real.sqrt n * ‖L 1‖ = tunnellSquare n * ‖L₁ 1‖ := by
  rcases squarefree_mod_eight hs with h|h
  · let _ : Fact (IsTunnellN n) := ⟨h⟩
    exact central_norm_restricted hL h₁
  · rw [(centralZero_iff hL).mp (centralZero_automatic hs h),
      (tunnellCounts_automatic h).square_zero,norm_zero,mul_zero,zero_mul]

end Conjectures.MathEncyclopedia.TunnellConverseOdd
