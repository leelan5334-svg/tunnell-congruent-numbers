import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMTwist
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A normalized primitive of a cusp form. If the form is H(q), then
H(0)=0 and H(q)/q extends holomorphically over the unit disc.
Pulling back its primitive gives a periodic primitive with limit zero
uniformly as the imaginary part tends to infinity.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

structure CuspPrimitive (f : ℍ → ℂ) (P : ℂ → ℂ) : Prop where
  deriv : ∀ τ : ℍ, HasDerivAt P (f τ) (τ:ℂ)
  vanish : Tendsto (fun τ : ℍ => P (τ:ℂ)) atImInfty (𝓝 0)

lemma hasDerivAt_param (h : ℝ) (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam h)
      (Function.Periodic.qParam h z * (2 * π * I / h)) z := by
  have hh := (((hasDerivAt_id' z).const_mul (2 * (π:ℂ) * I)).div_const (h:ℂ)).cexp
  simp only [mul_one] at hh
  exact hh

lemma param_periodic {h : ℝ} (hh : 0 < h) :
    Function.Periodic (Function.Periodic.qParam h) (h:ℂ) := by
  intro z
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold Function.Periodic.qParam
  rw [mul_add,add_div,mul_div_cancel_right₀ _ hn,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem cuspPrimitive_exists {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    ∃ P : ℂ → ℂ, CuspPrimitive f P ∧ Function.Periodic P (h:ℂ) := by
  let H := cuspFunction h f
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
  have hf : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hp (ModularFormClass.holo f)
      (ModularFormClass.bdd_at_infty f)
  have h₀ : H 0 = 0 := (CuspFormClass.zero_at_infty f).cuspFunction_apply_zero hh
  have hd := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0:ℂ) one_pos)).mpr hf
  obtain ⟨G,hG,hG'⟩ := hd.isExactOn_ball.with_val_at 0 0
  let D : ℂ := 2 * π * I / h
  have hD : D ≠ 0 := div_ne_zero two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
  let P := fun z : ℂ => G (Function.Periodic.qParam h z) / D
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · intro τ
    let q := Function.Periodic.qParam h (τ:ℂ)
    have hq : q ∈ Metric.ball (0:ℂ) 1 := by
      rw [Metric.mem_ball,dist_zero_right]
      exact Function.Periodic.norm_qParam_lt_one hh τ.im_pos
    have hh₁ : q * dslope H 0 q = f τ := by
      have he := sub_smul_dslope H 0 q
      rw [sub_zero,h₀,sub_zero,smul_eq_mul] at he
      exact he.trans (eq_cuspFunction τ hh.ne' hp)
    have he : (dslope H 0 q * (q * D)) / D = f τ := by
      rw [← mul_assoc,mul_div_cancel_right₀ _ hD,mul_comm,hh₁]
    rw [← he]
    exact ((hG' q hq).comp (τ:ℂ) (hasDerivAt_param h τ)).div_const D
  · have hc := (hG' 0 (Metric.mem_ball_self one_pos)).continuousAt
    have ht := (hc.tendsto.comp (qParam_tendsto_atImInfty hh)).div_const D
    rw [hG,zero_div] at ht
    exact ht
  · intro z
    unfold P
    rw [param_periodic hh z]

lemma cmPrimitive_exists : ∃ P : ℂ → ℂ, CuspPrimitive fCM P ∧ Function.Periodic P 1 := by
  have h₁ : (1:ℝ) ∈ (Gamma0 32 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma0 32]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  simpa only [ofReal_one] using cuspPrimitive_exists fCM one_pos h₁

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
