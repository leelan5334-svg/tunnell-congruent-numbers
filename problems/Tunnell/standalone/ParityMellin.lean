import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- The Fricke multiplier on the imaginary axis has the opposite sign
   to the coefficient of M τ², since (i t)² = -t². -/

namespace TunnellParity

open Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

/-- Reflection for the completed Mellin transform of a weight-two cusp form.
    The level is displayed separately from the completion used by Mathlib. -/
theorem completed_reflection {M : ℕ} [NeZero M] (F : CuspForm (Gamma0 M) 2)
    (ε : ℂ) (hfr : ∀ τ : ℍ,
      F (UpperHalfPlane.ofComplex (-1 / ((M : ℂ) * (τ : ℂ)))) =
        -ε * ((M : ℂ) * (τ : ℂ)^2) * F τ) (s : ℂ) :
    (M : ℂ)^s * ModularForm.Λ (by norm_num : (0 : ℤ) < 2) F s =
      ε * (M : ℂ) * ModularForm.Λ (by norm_num : (0 : ℤ) < 2) F (2-s) := by
  let g : ℝ → ℂ := fun t => F (UpperHalfPlane.ofComplex (I * (t : ℂ)))
  have hM : 0 < M := NeZero.pos M
  have haxis (t : ℝ) (ht : 0 < t) :
      g (((M : ℝ) * t)⁻¹) = (ε * (M : ℂ)) • ((t : ℂ) ^ (2 : ℂ) • g t) := by
    have him : 0 < (I * (t : ℂ)).im := by simp [ht]
    have h := hfr (UpperHalfPlane.ofComplex (I * (t : ℂ)))
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him] at h
    have harg : -1 / ((M : ℂ) * (I * (t : ℂ))) = I * ((((M : ℝ) * t)⁻¹ : ℝ) : ℂ) := by
      push_cast
      have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [hm,ht',I_ne_zero]
      rw [I_sq]
    rw [harg,mul_pow,I_sq] at h
    dsimp only [g]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him,h,smul_eq_mul,smul_eq_mul,cpow_two]
    ring
  have hscale : mellin (fun t : ℝ => g (((M : ℝ) * t)⁻¹)) (-s) =
      (M : ℂ)^s * mellin g s := by
    have h := mellin_comp_mul_left (fun t : ℝ => g t⁻¹) (-s)
      (show (0 : ℝ) < M from Nat.cast_pos.mpr hM)
    rw [mellin_comp_inv] at h
    simpa only [neg_neg,Complex.ofReal_natCast,smul_eq_mul] using h
  have htransform : mellin (fun t : ℝ => g (((M : ℝ) * t)⁻¹)) (-s) =
      mellin (fun t : ℝ => (ε * (M : ℂ)) • ((t : ℂ) ^ (2 : ℂ) • g t)) (-s) := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact congrArg (fun z : ℂ => (t : ℂ) ^ (-s - 1) • z) (haxis t ht)
  rw [CuspForm.Λ_eq_mellin]
  change (M : ℂ)^s * mellin g s = ε * (M : ℂ) * mellin g (2-s)
  rw [← hscale,htransform,mellin_const_smul,mellin_cpow_smul,smul_eq_mul,
    show -s + 2 = 2 - s by ring]

end TunnellParity

#print axioms TunnellParity.completed_reflection
