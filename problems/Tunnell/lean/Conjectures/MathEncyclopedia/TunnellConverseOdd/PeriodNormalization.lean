import Conjectures.MathEncyclopedia.TunnellConverseOdd.PeriodReflection
import Conjectures.MathEncyclopedia.TunnellConverseOdd.PeriodFricke

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Both boundary coefficients in the symbol vanish separately for the CM
primitive. The resulting identity includes discriminant −4, where one
cannot discard an arbitrary symbol's boundary terms by character averaging.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

scoped instance tunnellOne : Fact (IsTunnellN 1) := ⟨⟨squarefree_one,by decide⟩⟩

variable {P : ℂ → ℂ} (hP : CuspPrimitive fCM P) (hp : Function.Periodic P 1)

include hP hp

theorem CuspPrimitive.oddLimit_formula (x : ℚ) :
    oddLimit P x = (periodCandidate 5 x : ℂ) * μ (oddLimit P) 4 := by
  have H := (hP.symbol hp).decompose candidate5 x
  rw [hP.mu_three_eight hp,← hP.mu_four_eight,sub_self,mul_zero,mul_zero,add_zero,add_zero] at H
  linear_combination H / 2

variable {n : ℕ} [Fact (IsTunnellN n)] {k : OrderKind}

theorem CuspPrimitive.average_formula (hm : OrderMatches k n) :
    average n (quadDisc n) (cuspLimit P) =
      ((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * μ (oddLimit P) 4 := by
  have H := average_oddLimit n hp
  rw [funext (hP.oddLimit_formula hp),average_complex_mul,average_complex_rat,
    period_eq_trace hm,Rat.cast_mul,Rat.cast_ofNat] at H
  linear_combination -H / 2

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

theorem CuspPrimitive.completed_normalized (hm : OrderMatches k n)
    (f : CuspForm Γ 2) (hf : ∀ τ : ℍ, cmAverage n τ = discGauss n * f τ) :
    (discGauss n * I) * ModularForm.Λ (by norm_num : (0:ℤ) < 2) f 1 =
      -(((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * μ (oddLimit P) 4) := by
  rw [hP.completed_average f hf,hP.average_formula hp hm,mul_neg,
    mul_div_cancel₀ _ (mul_ne_zero (discGauss_ne_zero _) I_ne_zero)]

omit hP hp in
lemma gross_one :
    6*grossTrace .Ri 1 1 - grossTrace .Ri 1 5 = 1 := by
  rw [grossTrace_Ri_diff (by decide),tunnellOddDiff,oddSet_one (by decide),
    oddSet_one (by decide),Set.ncard_pair (by decide)]
  norm_num

omit hP hp in
theorem central_gauss_formula (hm : OrderMatches k n)
    (f : CuspForm Γ 2) (hf : ∀ τ : ℍ, cmAverage n τ = discGauss n * f τ) :
    discGauss n * ModularForm.L (by norm_num : (0:ℤ) < 2) f 1 =
      ((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * discGauss 1 *
      ModularForm.L (by norm_num : (0:ℤ) < 2) (fCongruentOdd 1) 1 := by
  obtain ⟨Q,hQ,hq⟩ := cmPrimitive_exists
  have h₀ := hQ.completed_normalized hq (k := .Ri) (n := 1) rfl
    (fCongruentOdd 1) (cmAverage_odd odd_one)
  rw [gross_one,Rat.cast_one,one_mul] at h₀
  have hn := hQ.completed_normalized hq hm f hf
  rw [← mul_neg,← h₀] at hn
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero,
    ModularForm.L_apply_of_ne_zero _ _ one_ne_zero]
  apply mul_left_cancel₀ I_ne_zero
  linear_combination (2 / Complex.Gammaℂ 1) * hn

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
