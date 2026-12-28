import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralFormula

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Positivity of the common scale and the exact formula with the existence
of the analytic continuation included. Both are independent of the rank
implication needed to produce a rational triangle.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

variable {n : ℕ} {L : ℂ → ℂ}

theorem CurveAnalytic.value_one (hL : CurveAnalytic (congruentCurve 1) L) :
    L 1 = (‖L 1‖:ℂ) := by
  let F := fun t : ℝ => fCongruentOdd 1 (ofComplex (I*t))
  let A := ∫ t in Set.Ioi (0:ℝ), ‖F t‖
  have hA : 0 ≤ A := integral_nonneg fun t => norm_nonneg (F t)
  have hh : (∫ t in Set.Ioi (0:ℝ), F t) = (A:ℂ) := by
    unfold A
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    obtain ⟨r,hr,he⟩ := fCM_I_mul_eq_ofReal_pos ht
    change F t = (‖F t‖:ℂ)
    unfold F
    rw [fCongruentOdd_one_apply,he,Complex.norm_of_nonneg hr.le]
  have hv : L 1 = ((A * (2 / (1 / π)) : ℝ):ℂ) := by
    rw [hL.unique (hasProd_congruentCurve_fCongruentOdd squarefree_one odd_one),
      ModularForm.L_apply_of_ne_zero _ _ one_ne_zero,Complex.Gammaℂ_one,CuspForm.Λ_eq_mellin]
    have hm : mellin F 1 = ∫ t in Set.Ioi (0:ℝ), F t := by simp [mellin]
    rw [show mellin (fun t : ℝ => fCongruentOdd 1 (ofComplex (I*t))) 1 = _ from hm,hh]
    push_cast
    rfl
  rw [hv,Complex.norm_of_nonneg (by positivity)]

theorem CurveAnalytic.value_eq_norm (hs : Squarefree n)
    (hL : CurveAnalytic (congruentCurve n) L) : L 1 = (‖L 1‖:ℂ) := by
  obtain ⟨L₁,h₁,_⟩ := curveAnalytic_existsUnique squarefree_one
  have hc := hL.central_value hs h₁
  have hr := congrArg (Complex.ofReal) (hL.central_norm hs h₁)
  rw [ofReal_mul,ofReal_mul,← h₁.value_one] at hr
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero))).ne') (hc.trans hr.symm)

theorem CurveAnalytic.positive_iff (hs : Squarefree n)
    (hL : CurveAnalytic (congruentCurve n) L) :
    0 < (L 1).re ↔ ¬ TunnellCounts n := by
  have he := (counts_iff_centralZero hs).trans (centralZero_iff hL)
  rw [he,congrArg Complex.re (hL.value_eq_norm hs),ofReal_re,norm_pos_iff]

theorem tunnell_value_formula :
    ∃ Ω : ℝ, 0 < Ω ∧ ∀ n : ℕ, Squarefree n →
      ∃ L : ℂ → ℂ, CurveAnalytic (congruentCurve n) L ∧
        L 1 = (‖L 1‖:ℂ) ∧ (Real.sqrt n:ℂ) * L 1 = (tunnellSquare n:ℂ) * Ω := by
  obtain ⟨L₁,h₁,_⟩ := curveAnalytic_existsUnique squarefree_one
  have hn : L₁ 1 ≠ 0 := fun h => centralZero_one_impossible ((centralZero_iff h₁).mpr h)
  refine ⟨‖L₁ 1‖,norm_pos_iff.mpr hn,fun n hs => ?_⟩
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  exact ⟨L,hL,hL.value_eq_norm hs,by rw [← h₁.value_one,hL.central_value hs h₁]⟩

end Conjectures.MathEncyclopedia.TunnellConverseOdd
