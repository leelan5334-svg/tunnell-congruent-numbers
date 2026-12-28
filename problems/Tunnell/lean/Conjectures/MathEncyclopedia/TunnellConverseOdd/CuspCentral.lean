import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspAverage
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspSymbol
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspIntegral

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
From periods to the central value. The formula is valid for a general
twist matching the explicitly constructed character sum. The q-expansion
identities specialize it to both congruent-number twists.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
  {n : ℕ} [Fact (IsTunnellN n)] {P : ℂ → ℂ}

theorem CuspPrimitive.completed_average (hP : CuspPrimitive fCM P)
    (f : CuspForm Γ 2) (hf : ∀ τ : ℍ, cmAverage n τ = discGauss n * f τ) :
    ModularForm.Λ (by norm_num : (0:ℤ) < 2) f 1 =
      -(average n (quadDisc n) (cuspLimit P) / (discGauss n * I)) := by
  let F := fun t : ℝ => avgPrimitive P n (I*t) / (discGauss n * I)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (f (ofComplex (I*t))) t := by
    have he : ((ofComplex (I*t) : ℍ):ℂ) = I*t := by
      rw [ofComplex_apply_of_im_pos (by simpa using ht)]
    have H := hf (ofComplex (I*t))
    rw [he] at H
    have h := (hP.vertical_deriv n ht).div_const (discGauss n * I)
    rw [H,mul_right_comm, mul_div_cancel_left₀ _ (mul_ne_zero (discGauss_ne_zero n) I_ne_zero)] at h
    exact h
  have h₀ := (hP.avg_zero n).div_const (discGauss n * I)
  have hTop := (hP.avg_infty n).div_const (discGauss n * I)
  rw [cusp_completed_at_one f hd h₀ hTop,zero_div,zero_sub]

theorem CuspPrimitive.completed_trace (hP : CuspPrimitive fCM P)
    (hp : Function.Periodic P 1) (f : CuspForm Γ 2)
    (hf : ∀ τ : ℍ, cmAverage n τ = discGauss n * f τ)
    {k : OrderKind} (hm : OrderMatches k n) (h : n ≠ 1) :
    2 * (discGauss n * I) * ModularForm.Λ (by norm_num : (0:ℤ) < 2) f 1 =
      -(((6*grossTrace k n 1 - grossTrace k n 5 : ℚ) : ℂ) * μ (oddLimit P) 3) := by
  rw [hP.completed_average f hf,← hP.trace_period hm h hp,mul_assoc,mul_neg,
    mul_div_cancel₀ _ (mul_ne_zero (discGauss_ne_zero n) I_ne_zero),mul_neg]

theorem L_one_zero_of_counts (f : CuspForm Γ 2)
    (hf : ∀ τ : ℍ, cmAverage n τ = discGauss n * f τ) (h : TunnellCounts n) :
    ModularForm.L (by norm_num : (0:ℤ) < 2) f 1 = 0 := by
  obtain ⟨P,hP,hp⟩ := cmPrimitive_exists
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero,hP.completed_average f hf,
    hP.period_zero hp h,zero_div,neg_zero,zero_mul]

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
