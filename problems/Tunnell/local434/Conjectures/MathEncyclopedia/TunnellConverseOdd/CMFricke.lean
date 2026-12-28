import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMForm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fricke Involutions and Central L-Value Nonvanishing for `fCM` and `fCM2`

We prove:
1. `fCM2_fricke`: `fCM2 (-1 / (64 τ)) = -64 τ² fCM2 τ`.
2. `fCM_fricke`: `fCM (-1 / (32 τ)) = -32 τ² fCM τ` (via `S` and the 45-degree Gaussian bijection).
3. `fCM_I_mul_eq_ofReal_pos`: `fCM (I * t) ∈ ℝ_{> 0}` for all `t > 0`.
4. `L_fCM_one_ne_zero`: `ModularForm.L _ fCM 1 ≠ 0`.
-/

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

private lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma neg_I_mul_shThetaDeriv_zero_negQuarter {τ : ℂ} (hτ : 0 < τ.im) :
    (-I) * shThetaDeriv 0 (-1 / 4) τ =
      -2 * ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ) := by
  rw [shThetaDeriv_eq_tsum 0 (-1 / 4) hτ]
  have hs : Summable (shThetaDerivTerm 0 (-1 / 4) τ) := by
    refine Summable.of_norm_bounded (by simpa using summable_abs_shift_pow_mul_exp 0 1 hτ) fun n => ?_
    rw [norm_shThetaDerivTerm_eq]; apply le_of_eq; simp [neg_mul]
  let e : (Fin 4 × ℤ) ≃ ℤ :=
    { toFun := fun ⟨r, k⟩ => 4 * k + (r.val : ℤ)
      invFun := fun n => (⟨(n % 4).toNat, by omega⟩, n / 4)
      left_inv := by rintro ⟨⟨r, hr⟩, k⟩; ext <;> dsimp <;> omega
      right_inv := by intro n; dsimp; omega }
  have hsplit : ∑' n : ℤ, shThetaDerivTerm 0 (-1 / 4) τ n =
      ∑ r : Fin 4, ∑' k : ℤ, shThetaDerivTerm 0 (-1 / 4) τ (4 * k + (r.val : ℤ)) := by
    rw [← e.tsum_eq]
    have hse : Summable (shThetaDerivTerm 0 (-1 / 4) τ ∘ e) := e.summable_iff.mpr hs
    have hprod := hse.tsum_prod' (fun r => hse.comp_injective (fun k₁ k₂ h => by simpa using h))
    exact hprod.trans (tsum_fintype _)
  rw [hsplit, Fin.sum_univ_four]
  have h0 : ∑' k : ℤ, shThetaDerivTerm 0 (-1 / 4) τ (4 * k + 0) = 0 := by
    apply complex_eq_zero_of_eq_neg
    rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, shThetaDerivTerm, shThetaTerm, add_zero, ofReal_zero]
    rw [Complex.exp_add, Complex.exp_add]
    have hex1 : cexp (2 * π * I * ↑(4 * -k) * ↑(-1 / 4 : ℝ)) = 1 := by
      rw [show 2 * π * I * ↑(4 * -k) * ↑(-1 / 4 : ℝ) = 2 * π * I * ((k : ℤ) : ℂ) by push_cast; ring,
        cexp_two_pi_I_int']
    have hex2 : cexp (2 * π * I * ↑(4 * k) * ↑(-1 / 4 : ℝ)) = 1 := by
      rw [show 2 * π * I * ↑(4 * k) * ↑(-1 / 4 : ℝ) = 2 * π * I * ((-k : ℤ) : ℂ) by push_cast; ring,
        cexp_two_pi_I_int']
    rw [hex1, hex2, mul_one, mul_one]
    have hsq : (↑(4 * -k) : ℂ) ^ 2 = (↑(4 * k) : ℂ) ^ 2 := by push_cast; ring
    rw [hsq]; push_cast; ring
  have h2 : ∑' k : ℤ, shThetaDerivTerm 0 (-1 / 4) τ (4 * k + 2) = 0 := by
    apply complex_eq_zero_of_eq_neg
    let σ : ℤ ≃ ℤ :=
      { toFun := fun k => -k - 1
        invFun := fun k => -k - 1
        left_inv := fun k => by ring
        right_inv := fun k => by ring }
    rw [← tsum_neg, ← σ.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [σ, Equiv.coe_fn_mk, shThetaDerivTerm, shThetaTerm, add_zero, ofReal_zero]
    rw [Complex.exp_add, Complex.exp_add]
    have hex1 : cexp (2 * π * I * ↑(4 * (-k - 1) + 2) * ↑(-1 / 4 : ℝ)) = -1 := by
      rw [show 2 * π * I * ↑(4 * (-k - 1) + 2) * ↑(-1 / 4 : ℝ) =
          π * I + 2 * π * I * ((k : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, cexp_two_pi_I_int', mul_one, Complex.exp_pi_mul_I]
    have hex2 : cexp (2 * π * I * ↑(4 * k + 2) * ↑(-1 / 4 : ℝ)) = -1 := by
      rw [show 2 * π * I * ↑(4 * k + 2) * ↑(-1 / 4 : ℝ) =
          -(π * I) + 2 * π * I * ((-k : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, cexp_two_pi_I_int', mul_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hex1, hex2]
    have hsq : (↑(4 * (-k - 1) + 2) : ℂ) ^ 2 = (↑(4 * k + 2) : ℂ) ^ 2 := by push_cast; ring
    rw [hsq]; push_cast; ring
  have h1 : ∑' k : ℤ, shThetaDerivTerm 0 (-1 / 4) τ (4 * k + 1) =
      (-I) * ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [shThetaDerivTerm, shThetaTerm, add_zero, ofReal_zero]
    rw [Complex.exp_add]
    have hex : cexp (2 * π * I * ↑(4 * k + 1) * ↑(-1 / 4 : ℝ)) = -I := by
      rw [show 2 * π * I * ↑(4 * k + 1) * ↑(-1 / 4 : ℝ) =
          -(π / 2 * I) + 2 * π * I * ((-k : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, cexp_two_pi_I_int', mul_one, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hex]; push_cast; ring
  have h3 : ∑' k : ℤ, shThetaDerivTerm 0 (-1 / 4) τ (4 * k + 3) =
      (-I) * ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ) := by
    let σ : ℤ ≃ ℤ :=
      { toFun := fun k => -k - 1
        invFun := fun k => -k - 1
        left_inv := fun k => by ring
        right_inv := fun k => by ring }
    rw [← σ.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [σ, Equiv.coe_fn_mk, shThetaDerivTerm, shThetaTerm, add_zero, ofReal_zero]
    rw [Complex.exp_add]
    have hex : cexp (2 * π * I * ↑(4 * (-k - 1) + 3) * ↑(-1 / 4 : ℝ)) = I := by
      rw [show 2 * π * I * ↑(4 * (-k - 1) + 3) * ↑(-1 / 4 : ℝ) =
          π / 2 * I + 2 * π * I * ((k : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, cexp_two_pi_I_int', mul_one, Complex.exp_pi_div_two_mul_I]
    have hsq : (↑(4 * (-k - 1) + 3) : ℂ) ^ 2 = (((4 * k + 1) ^ 2 : ℤ) : ℂ) := by push_cast; ring
    rw [hex, hsq]; push_cast; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show ((3 : Fin 4).val : ℤ) = 3 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [h0, h1, h2, h3]
  set S : ℂ := ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ)
  ring_nf
  rw [I_sq]
  ring

private lemma shTheta_zero_add_negHalf {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta 0 0 τ + shTheta 0 (-1 / 2) τ =
      2 * ∑' m : ℤ, cexp (π * I * ((2 * m) ^ 2 : ℤ) * τ) := by
  have hs0 : Summable (shThetaTerm 0 0 τ) := by
    refine Summable.of_norm_bounded (by simpa using summable_abs_shift_pow_mul_exp 0 0 hτ) fun n => ?_
    rw [norm_shThetaTerm_eq]; apply le_of_eq; simp [neg_mul]
  have hs1 : Summable (shThetaTerm 0 (-1 / 2) τ) := by
    refine Summable.of_norm_bounded (by simpa using summable_abs_shift_pow_mul_exp 0 0 hτ) fun n => ?_
    rw [norm_shThetaTerm_eq]; apply le_of_eq; simp [neg_mul]
  rw [shTheta_eq_tsum 0 0 hτ, shTheta_eq_tsum 0 (-1 / 2) hτ, ← hs0.tsum_add hs1,
    tsum_int_even_odd (hs0.add hs1)]
  have hodd : ∑' m : ℤ, (shThetaTerm 0 0 τ (2 * m + 1) + shThetaTerm 0 (-1 / 2) τ (2 * m + 1)) = 0 := by
    have hterm : ∀ m : ℤ, shThetaTerm 0 0 τ (2 * m + 1) + shThetaTerm 0 (-1 / 2) τ (2 * m + 1) = 0 := by
      intro m
      simp only [shThetaTerm, add_zero, ofReal_zero, mul_zero, Complex.exp_add]
      have hex : cexp (2 * π * I * ↑(2 * m + 1) * ↑(-1 / 2 : ℝ)) = -1 := by
        rw [show 2 * π * I * ↑(2 * m + 1) * ↑(-1 / 2 : ℝ) =
            -(π * I) + 2 * π * I * ((-m : ℤ) : ℂ) by push_cast; ring,
          Complex.exp_add, cexp_two_pi_I_int', mul_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hex]; ring
    simp [hterm]
  rw [hodd, add_zero, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [shThetaTerm, add_zero, ofReal_zero, mul_zero, Complex.exp_add]
  have hex : cexp (2 * π * I * ↑(2 * m) * ↑(-1 / 2 : ℝ)) = 1 := by
    rw [show 2 * π * I * ↑(2 * m) * ↑(-1 / 2 : ℝ) = 2 * π * I * ((-m : ℤ) : ℂ) by push_cast; ring,
      cexp_two_pi_I_int']
  rw [hex]; push_cast; ring

private lemma shTheta_zero_sub_negHalf {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta 0 0 τ - shTheta 0 (-1 / 2) τ =
      2 * ∑' m : ℤ, cexp (π * I * ((2 * m + 1) ^ 2 : ℤ) * τ) := by
  have hs0 : Summable (shThetaTerm 0 0 τ) := by
    refine Summable.of_norm_bounded (by simpa using summable_abs_shift_pow_mul_exp 0 0 hτ) fun n => ?_
    rw [norm_shThetaTerm_eq]; apply le_of_eq; simp [neg_mul]
  have hs1 : Summable (shThetaTerm 0 (-1 / 2) τ) := by
    refine Summable.of_norm_bounded (by simpa using summable_abs_shift_pow_mul_exp 0 0 hτ) fun n => ?_
    rw [norm_shThetaTerm_eq]; apply le_of_eq; simp [neg_mul]
  rw [shTheta_eq_tsum 0 0 hτ, shTheta_eq_tsum 0 (-1 / 2) hτ, ← hs0.tsum_sub hs1,
    tsum_int_even_odd (hs0.sub hs1)]
  have heven : ∑' m : ℤ, (shThetaTerm 0 0 τ (2 * m) - shThetaTerm 0 (-1 / 2) τ (2 * m)) = 0 := by
    have hterm : ∀ m : ℤ, shThetaTerm 0 0 τ (2 * m) - shThetaTerm 0 (-1 / 2) τ (2 * m) = 0 := by
      intro m
      simp only [shThetaTerm, add_zero, ofReal_zero, mul_zero, Complex.exp_add]
      have hex : cexp (2 * π * I * ↑(2 * m) * ↑(-1 / 2 : ℝ)) = 1 := by
        rw [show 2 * π * I * ↑(2 * m) * ↑(-1 / 2 : ℝ) = 2 * π * I * ((-m : ℤ) : ℂ) by push_cast; ring,
          cexp_two_pi_I_int']
      rw [hex]; ring
    simp [hterm]
  rw [heven, zero_add, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [shThetaTerm, add_zero, ofReal_zero, mul_zero, Complex.exp_add]
  have hex : cexp (2 * π * I * ↑(2 * m + 1) * ↑(-1 / 2 : ℝ)) = -1 := by
    rw [show 2 * π * I * ↑(2 * m + 1) * ↑(-1 / 2 : ℝ) =
        -(π * I) + 2 * π * I * ((-m : ℤ) : ℂ) by push_cast; ring,
      Complex.exp_add, cexp_two_pi_I_int', mul_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hex]; push_cast; ring

private lemma shThetaProd_S_eval (τ : ℍ) (c : ℝ) :
    shThetaDeriv (1 / 4) 0 (-1 / (τ : ℂ)) * shTheta c 0 (-1 / (τ : ℂ)) =
      (-I) * (τ : ℂ) ^ 2 * (shThetaDeriv 0 (-1 / 4) (τ : ℂ) * shTheta 0 (-c) (τ : ℂ)) := by
  have hS := congrFun (shThetaProd_slash_S (1 / 4) 0 c 0) τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_S_smul] at hS
  have hden : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    change (((1 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((0 : ℤ) : ℝ) : ℂ) = (τ : ℂ)
    norm_num
  have hact1 : igusaAct ModularGroup.S (1 / 4) 0 = (0, -1 / 4) := by
    simp only [igusaAct, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg]
    ext <;> norm_num
  have hact2 : igusaAct ModularGroup.S c 0 = (0, -c) := by
    simp only [igusaAct, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg]
    ext <;> ring
  have hpsi1 : igusaPsi ModularGroup.S (1 / 4) 0 = 0 := by
    simp only [igusaPsi, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg]
    norm_num
  have hpsi2 : igusaPsi ModularGroup.S c 0 = 0 := by
    simp only [igusaPsi, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg]
    ring
  rw [hden, hact1, hact2, hpsi1, hpsi2] at hS
  simp only [shThetaProd, ofReal_zero, add_zero, mul_zero, Complex.exp_zero, mul_one] at hS
  have hinv : (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) := by rw [inv_neg]; ring
  have hz : (τ : ℂ) ^ (-2 : ℤ) = ((τ : ℂ) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg (α := ℂ), zpow_natCast]
  rw [hinv, hz] at hS
  have hsqne : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 τ.ne_zero
  calc shThetaDeriv (1 / 4) 0 (-1 / ↑τ) * shTheta c 0 (-1 / ↑τ)
      = (shThetaDeriv (1 / 4) 0 (-1 / ↑τ) * shTheta c 0 (-1 / ↑τ) * ((↑τ) ^ 2)⁻¹) * (↑τ) ^ 2 := by
          rw [mul_assoc, inv_mul_cancel₀ hsqne, mul_one]
    _ = ((-I) * (shThetaDeriv 0 (-1 / 4) ↑τ * shTheta 0 (-c) ↑τ)) * (↑τ) ^ 2 := by rw [hS]
    _ = _ := by ring

lemma fCM2_fricke (τ : ℍ) :
    fCM2 (UpperHalfPlane.ofComplex (-1 / (64 * (τ : ℂ)))) = -64 * (τ : ℂ) ^ 2 * fCM2 τ := by
  have hτ2_im : 0 < (2 * (τ : ℂ)).im := by
    simp [UpperHalfPlane.coe_im, τ.im_pos]
  have him : 0 < (-1 / (64 * (τ : ℂ))).im := by
    have h64 : (0 : ℝ) < 64 := by norm_num
    rw [show -1 / (64 * (τ : ℂ)) = (-(64 * (τ : ℂ)))⁻¹ by rw [inv_neg]; ring,
      Complex.inv_im]
    have : (-(64 * (τ : ℂ))).im = -64 * τ.im := by simp [UpperHalfPlane.coe_im]
    rw [this, neg_mul, neg_neg]
    exact div_pos (mul_pos h64 τ.im_pos)
      (Complex.normSq_pos.mpr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) τ.ne_zero)))
  rw [fCM2_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  have h32eq : 32 * (-1 / (64 * (τ : ℂ))) = -1 / (2 * (τ : ℂ)) := by field_simp [τ.ne_zero]; ring
  rw [h32eq]
  let τ2 : ℍ := ⟨2 * (τ : ℂ), hτ2_im⟩
  have hS0 : shThetaDeriv (1 / 4) 0 (-1 / (2 * (τ : ℂ))) * shTheta 0 0 (-1 / (2 * (τ : ℂ))) =
      (-I) * (2 * (τ : ℂ)) ^ 2 * (shThetaDeriv 0 (-1 / 4) (2 * (τ : ℂ)) * shTheta 0 0 (2 * (τ : ℂ))) := by
    simpa [τ2] using shThetaProd_S_eval τ2 0
  have hS1 : shThetaDeriv (1 / 4) 0 (-1 / (2 * (τ : ℂ))) * shTheta (1 / 2) 0 (-1 / (2 * (τ : ℂ))) =
      (-I) * (2 * (τ : ℂ)) ^ 2 * (shThetaDeriv 0 (-1 / 4) (2 * (τ : ℂ)) * shTheta 0 (-1 / 2) (2 * (τ : ℂ))) := by
    simpa [τ2, neg_div] using shThetaProd_S_eval τ2 (1 / 2)
  rw [mul_assoc, mul_add, hS0, hS1]
  rw [show 4 * ((-I) * (2 * (τ : ℂ)) ^ 2 *
        (shThetaDeriv 0 (-1 / 4) (2 * (τ : ℂ)) * shTheta 0 0 (2 * (τ : ℂ))) +
      (-I) * (2 * (τ : ℂ)) ^ 2 *
        (shThetaDeriv 0 (-1 / 4) (2 * (τ : ℂ)) * shTheta 0 (-1 / 2) (2 * (τ : ℂ)))) =
      16 * (τ : ℂ) ^ 2 * ((-I) * shThetaDeriv 0 (-1 / 4) (2 * (τ : ℂ))) *
        (shTheta 0 0 (2 * (τ : ℂ)) + shTheta 0 (-1 / 2) (2 * (τ : ℂ))) by ring]
  rw [neg_I_mul_shThetaDeriv_zero_negQuarter hτ2_im, shTheta_zero_add_negHalf hτ2_im]
  rw [fCM2_apply, four_mul_shThetaDeriv_quarter_32 τ.2, shTheta_add_half_32 τ.2]
  have heq1 : (∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * (2 * (τ : ℂ)))) =
      ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (2 * π * I * ((4 * k + 1) ^ 2 : ℤ) * (τ : ℂ)) := by
    refine tsum_congr fun k => by apply congrArg (((4 * k + 1 : ℤ) : ℂ) * ·); apply congrArg Complex.exp; ring
  have heq2 : (∑' m : ℤ, cexp (π * I * ((2 * m) ^ 2 : ℤ) * (2 * (τ : ℂ)))) =
      ∑' r : ℤ, cexp (2 * π * I * (4 * r ^ 2 : ℤ) * (τ : ℂ)) := by
    refine tsum_congr fun m => by apply congrArg Complex.exp; push_cast; ring
  rw [heq1, heq2]
  ring

lemma fCM_fricke (τ : ℍ) :
    fCM (UpperHalfPlane.ofComplex (-1 / (32 * (τ : ℂ)))) = -32 * (τ : ℂ) ^ 2 * fCM τ := by
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have him : 0 < (-1 / (32 * (τ : ℂ))).im := by
    have h32 : (0 : ℝ) < 32 := by norm_num
    rw [show -1 / (32 * (τ : ℂ)) = (-(32 * (τ : ℂ)))⁻¹ by rw [inv_neg]; ring, Complex.inv_im]
    have : (-(32 * (τ : ℂ))).im = -32 * τ.im := by simp [UpperHalfPlane.coe_im]
    rw [this, neg_mul, neg_neg]
    exact div_pos (mul_pos h32 τ.im_pos)
      (Complex.normSq_pos.mpr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hτ_ne)))
  rw [fCM_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  have h32eq : 32 * (-1 / (32 * (τ : ℂ))) = -1 / (τ : ℂ) := by field_simp [hτ_ne]
  rw [h32eq]
  have hS0 : shThetaDeriv (1 / 4) 0 (-1 / (τ : ℂ)) * shTheta 0 0 (-1 / (τ : ℂ)) =
      (-I) * (τ : ℂ) ^ 2 * (shThetaDeriv 0 (-1 / 4) (τ : ℂ) * shTheta 0 0 (τ : ℂ)) := by
    simpa using shThetaProd_S_eval τ 0
  have hS1 : shThetaDeriv (1 / 4) 0 (-1 / (τ : ℂ)) * shTheta (1 / 2) 0 (-1 / (τ : ℂ)) =
      (-I) * (τ : ℂ) ^ 2 * (shThetaDeriv 0 (-1 / 4) (τ : ℂ) * shTheta 0 (-1 / 2) (τ : ℂ)) := by
    simpa [neg_div] using shThetaProd_S_eval τ (1 / 2)
  rw [mul_assoc, mul_sub, hS0, hS1]
  rw [show 4 * ((-I) * (τ : ℂ) ^ 2 * (shThetaDeriv 0 (-1 / 4) (τ : ℂ) * shTheta 0 0 (τ : ℂ)) -
      (-I) * (τ : ℂ) ^ 2 * (shThetaDeriv 0 (-1 / 4) (τ : ℂ) * shTheta 0 (-1 / 2) (τ : ℂ))) =
      4 * (τ : ℂ) ^ 2 * ((-I) * shThetaDeriv 0 (-1 / 4) (τ : ℂ)) *
        (shTheta 0 0 (τ : ℂ) - shTheta 0 (-1 / 2) (τ : ℂ)) by ring]
  rw [neg_I_mul_shThetaDeriv_zero_negQuarter τ.2, shTheta_zero_sub_negHalf τ.2]
  have hrot : (∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ)) *
      (∑' m : ℤ, cexp (π * I * ((2 * m + 1) ^ 2 : ℤ) * τ)) = 2 * fCM τ := by
    have hs1 : Summable (fun k : ℤ => ‖((4 * k + 1 : ℤ) : ℂ) *
        cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ)‖) := by
      have h16 : 0 < 16 * τ.im := by linarith [τ.im_pos]
      have hdom := (summable_abs_shift_pow_mul_exp (1 / 4) 1 h16).mul_left 4
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      rw [norm_mul, Complex.norm_exp,
        show (((4 * k + 1) ^ 2 : ℤ) : ℂ) = (((4 * (k : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        re_pi_I_mul_real, UpperHalfPlane.coe_im]
      have habs : ‖((4 * k + 1 : ℤ) : ℂ)‖ = 4 * |(k : ℝ) + 1 / 4| := by
        rw [show ((4 * k + 1 : ℤ) : ℂ) = ((4 * ((k : ℝ) + 1 / 4) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hexp : -π * (4 * (k : ℝ) + 1) ^ 2 * τ.im =
          -π * ((k : ℝ) + 1 / 4) ^ 2 * (16 * τ.im) := by ring
      rw [habs, hexp, pow_one]; apply le_of_eq; ring
    have hs2 : Summable (fun m : ℤ => ‖cexp (π * I * ((2 * m + 1) ^ 2 : ℤ) * τ)‖) := by
      have h4 : 0 < 4 * τ.im := by linarith [τ.im_pos]
      have hdom := summable_abs_shift_pow_mul_exp (1 / 2) 0 h4
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
      rw [Complex.norm_exp,
        show (((2 * m + 1) ^ 2 : ℤ) : ℂ) = (((2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        re_pi_I_mul_real, UpperHalfPlane.coe_im, pow_zero, one_mul]
      apply le_of_eq; congr 1; ring
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
    let sgn : ℤ → ℤ := fun r => if Even r then 1 else -1
    let toPair : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
      | Sum.inl (j, r) =>
        let a := (4 * j + 1) * sgn r + 2 * r
        let b := (4 * j + 1) * sgn r - 2 * r
        ((a - 1) / 4, (b - 1) / 2)
      | Sum.inr (j, r) =>
        let a := (4 * j + 1) * sgn r + 2 * r
        let b := 2 * r - (4 * j + 1) * sgn r
        ((a - 1) / 4, (b - 1) / 2)
    let fromPair : ℤ × ℤ → (ℤ × ℤ) ⊕ (ℤ × ℤ) := fun (k, m) =>
      let a := 4 * k + 1
      let b := 2 * m + 1
      let u := (a + b) / 2
      let v := (a - b) / 2
      if Even v then
        let r := v / 2
        Sum.inl ((u * sgn r - 1) / 4, r)
      else
        let r := u / 2
        Sum.inr ((v * sgn r - 1) / 4, r)
    have hsgn_sq : ∀ r : ℤ, sgn r * sgn r = 1 := fun r => by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mod : ∀ r : ℤ, (sgn r + 2 * r) % 4 = 1 := fun r => by
      dsimp [sgn]; rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · simp only [show Even (t + t) from ⟨t, rfl⟩, ↓reduceIte]; omega
      · have : ¬ Even (2 * t + 1) := by rintro ⟨u, hu⟩; omega
        simp only [this, ↓reduceIte]; omega
    let e : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := toPair
        invFun := fromPair
        left_inv := by
          rintro (⟨j, r⟩ | ⟨j, r⟩)
          · dsimp only [toPair, fromPair]
            have ha4 : 4 ∣ ((4 * j + 1) * sgn r + 2 * r - 1) := by
              have h1 := hsgn_mod r; dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
            have hb2 : 2 ∣ ((4 * j + 1) * sgn r - 2 * r - 1) := by
              dsimp [sgn]; split_ifs <;> omega
            have ha : 4 * (((4 * j + 1) * sgn r + 2 * r - 1) / 4) + 1 = (4 * j + 1) * sgn r + 2 * r := by
              omega
            have hb : 2 * (((4 * j + 1) * sgn r - 2 * r - 1) / 2) + 1 = (4 * j + 1) * sgn r - 2 * r := by
              omega
            rw [ha, hb]
            have hu : ((4 * j + 1) * sgn r + 2 * r + ((4 * j + 1) * sgn r - 2 * r)) / 2 =
                (4 * j + 1) * sgn r := by omega
            have hv : ((4 * j + 1) * sgn r + 2 * r - ((4 * j + 1) * sgn r - 2 * r)) / 2 = 2 * r := by
              omega
            rw [hu, hv, ite_eq_left_iff.mpr (fun h => (h ⟨r, by ring⟩).elim)]
            have hr2 : 2 * r / 2 = r := by omega
            rw [hr2, mul_assoc, hsgn_sq r, mul_one]
            congr 1; ext <;> [omega; rfl]
          · dsimp only [toPair, fromPair]
            have ha4 : 4 ∣ ((4 * j + 1) * sgn r + 2 * r - 1) := by
              have h1 := hsgn_mod r; dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
            have hb2 : 2 ∣ (2 * r - (4 * j + 1) * sgn r - 1) := by
              dsimp [sgn]; split_ifs <;> omega
            have ha : 4 * (((4 * j + 1) * sgn r + 2 * r - 1) / 4) + 1 = (4 * j + 1) * sgn r + 2 * r := by
              omega
            have hb : 2 * ((2 * r - (4 * j + 1) * sgn r - 1) / 2) + 1 = 2 * r - (4 * j + 1) * sgn r := by
              omega
            rw [ha, hb]
            have hu : ((4 * j + 1) * sgn r + 2 * r + (2 * r - (4 * j + 1) * sgn r)) / 2 = 2 * r := by
              omega
            have hv : ((4 * j + 1) * sgn r + 2 * r - (2 * r - (4 * j + 1) * sgn r)) / 2 =
                (4 * j + 1) * sgn r := by omega
            have hv_odd : ¬ Even ((4 * j + 1) * sgn r) := by
              dsimp [sgn]; split_ifs <;> (rintro ⟨t, ht⟩; omega)
            rw [hu, hv, ite_eq_right_iff.mpr (fun h => (hv_odd h).elim)]
            have hr2 : 2 * r / 2 = r := by omega
            rw [hr2, mul_assoc, hsgn_sq r, mul_one]
            congr 1; ext <;> [omega; rfl]
        right_inv := by
          rintro ⟨k, m⟩
          dsimp only [fromPair]
          set u := (4 * k + 1 + (2 * m + 1)) / 2
          set v := (4 * k + 1 - (2 * m + 1)) / 2
          have huv_sum : u + v = 4 * k + 1 := by omega
          have huv_sub : u - v = 2 * m + 1 := by omega
          by_cases hv : Even v
          · rw [ite_eq_left_iff.mpr (fun h => (h hv).elim)]
            dsimp only [toPair]
            obtain ⟨r, hr⟩ := hv
            have hr_eq : v / 2 = r := by omega
            rw [hr_eq]
            have hu_mod : (u * sgn r - 1) % 4 = 0 := by
              have h1 := hsgn_mod r
              dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
            have h4 : 4 * ((u * sgn r - 1) / 4) + 1 = u * sgn r := by omega
            rw [h4, mul_assoc, hsgn_sq r, mul_one]
            have h2r : 2 * r = v := by omega
            rw [h2r, huv_sum, huv_sub]
            ext <;> omega
          · rw [ite_eq_right_iff.mpr (fun h => (hv h).elim)]
            dsimp only [toPair]
            have hu_even : Even u := by
              rcases Int.even_or_odd u with he | ⟨t, ht⟩
              · exact he
              · exfalso; apply hv
                refine ⟨(4 * k + 1 - (2 * t + 1)) / 2, ?_⟩; omega
            obtain ⟨r, hr⟩ := hu_even
            have hr_eq : u / 2 = r := by omega
            rw [hr_eq]
            have hv_mod : (v * sgn r - 1) % 4 = 0 := by
              have h1 := hsgn_mod r
              dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
            have h4 : 4 * ((v * sgn r - 1) / 4) + 1 = v * sgn r := by omega
            rw [h4, mul_assoc, hsgn_sq r, mul_one]
            have h2r : 2 * r = u := by omega
            rw [h2r, add_comm v u, huv_sum, huv_sub]
            ext <;> omega }
    let F : ℤ × ℤ → ℂ := fun p =>
      (((4 * p.1 + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * p.1 + 1) ^ 2 : ℤ) * τ)) *
        cexp (π * I * ((2 * p.2 + 1) ^ 2 : ℤ) * τ)
    have hs_prod' : Summable F := by
      refine Summable.of_norm_bounded (hs1.mul_of_nonneg hs2
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) fun p => by
          dsimp [F]; rw [norm_mul]
    have hsum_e : ∑' p : ℤ × ℤ, F p = (∑' q : ℤ × ℤ, F (toPair (Sum.inl q))) +
        (∑' q : ℤ × ℤ, F (toPair (Sum.inr q))) := by
      rw [← e.tsum_eq]
      have hse : Summable (F ∘ e) := e.summable_iff.mpr hs_prod'
      exact (hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)
    change ∑' p : ℤ × ℤ, F p = 2 * fCM τ
    rw [hsum_e]
    have hhalf : ∀ side : Bool,
        (∑' q : ℤ × ℤ, F (if side then toPair (Sum.inl q) else toPair (Sum.inr q))) = fCM τ := by
      intro side
      have hterm : ∀ q : ℤ × ℤ,
          F (if side then toPair (Sum.inl q) else toPair (Sum.inr q)) =
          (((4 * q.1 + 1 : ℤ) : ℂ) * (sgn q.2 : ℂ) + 2 * (q.2 : ℂ)) *
            cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ) := by
        intro ⟨j, r⟩
        have ha4 : 4 ∣ ((4 * j + 1) * sgn r + 2 * r - 1) := by
          have h1 := hsgn_mod r; dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
        have ha : 4 * (((4 * j + 1) * sgn r + 2 * r - 1) / 4) + 1 = (4 * j + 1) * sgn r + 2 * r := by
          omega
        have hsq : ((4 * j + 1) * sgn r + 2 * r) ^ 2 + ((4 * j + 1) * sgn r - 2 * r) ^ 2 =
            2 * ((4 * j + 1) ^ 2 + 4 * r ^ 2) := by
          have h1 := hsgn_sq r; nlinarith
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, toPair, F]
          have hb2 : 2 ∣ (2 * r - (4 * j + 1) * sgn r - 1) := by dsimp [sgn]; split_ifs <;> omega
          have hb : 2 * ((2 * r - (4 * j + 1) * sgn r - 1) / 2) + 1 = 2 * r - (4 * j + 1) * sgn r := by
            omega
          rw [ha, hb, mul_assoc, ← Complex.exp_add]
          have hexp : π * I * ((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) * τ +
              π * I * (((2 * r - (4 * j + 1) * sgn r) ^ 2 : ℤ) : ℂ) * τ =
              2 * π * I * (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) * τ := by
            have hsq' : ((4 * j + 1) * sgn r + 2 * r) ^ 2 + (2 * r - (4 * j + 1) * sgn r) ^ 2 =
                2 * ((4 * j + 1) ^ 2 + 4 * r ^ 2) := by linarith
            have hsqC : ((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) +
                (((2 * r - (4 * j + 1) * sgn r) ^ 2 : ℤ) : ℂ) =
                2 * (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) := by exact_mod_cast hsq'
            have hfac : π * I * ((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) * τ +
                π * I * (((2 * r - (4 * j + 1) * sgn r) ^ 2 : ℤ) : ℂ) * τ =
                π * I * (((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) +
                  (((2 * r - (4 * j + 1) * sgn r) ^ 2 : ℤ) : ℂ)) * τ := by ring
            rw [hfac, hsqC]; ring
          rw [hexp]; push_cast; ring
        · simp only [↓reduceIte, toPair, F]
          have hb2 : 2 ∣ ((4 * j + 1) * sgn r - 2 * r - 1) := by dsimp [sgn]; split_ifs <;> omega
          have hb : 2 * (((4 * j + 1) * sgn r - 2 * r - 1) / 2) + 1 = (4 * j + 1) * sgn r - 2 * r := by
            omega
          rw [ha, hb, mul_assoc, ← Complex.exp_add]
          have hexp : π * I * ((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) * τ +
              π * I * ((((4 * j + 1) * sgn r - 2 * r) ^ 2 : ℤ) : ℂ) * τ =
              2 * π * I * (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) * τ := by
            have hsqC : ((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) +
                ((((4 * j + 1) * sgn r - 2 * r) ^ 2 : ℤ) : ℂ) =
                2 * (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) := by exact_mod_cast hsq
            have hfac : π * I * ((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) * τ +
                π * I * ((((4 * j + 1) * sgn r - 2 * r) ^ 2 : ℤ) : ℂ) * τ =
                π * I * (((((4 * j + 1) * sgn r + 2 * r) ^ 2 : ℤ) : ℂ) +
                  ((((4 * j + 1) * sgn r - 2 * r) ^ 2 : ℤ) : ℂ)) * τ := by ring
            rw [hfac, hsqC]; ring
          rw [hexp]; push_cast; ring
      rw [tsum_congr hterm]
      have h32 : 0 < 32 * τ.im := by linarith [τ.im_pos]
      have h8 : 0 < 8 * τ.im := by linarith [τ.im_pos]
      have hs_main : Summable (fun q : ℤ × ℤ =>
          (((4 * q.1 + 1 : ℤ) : ℂ) * (sgn q.2 : ℂ)) *
            cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ)) := by
        have h1 : Summable (fun j : ℤ => |(4 * j + 1 : ℝ)| *
            Real.exp (-2 * π * ((4 * j + 1 : ℝ) ^ 2) * τ.im)) := by
          have := (summable_abs_shift_pow_mul_exp (1 / 4) 1 h32).mul_left 4
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) this
          have habs : |(4 * j + 1 : ℝ)| = 4 * |(j : ℝ) + 1 / 4| := by
            rw [show (4 * j + 1 : ℝ) = 4 * ((j : ℝ) + 1 / 4) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hexp : -2 * π * ((4 * j + 1 : ℝ) ^ 2) * τ.im =
              -π * ((j : ℝ) + 1 / 4) ^ 2 * (32 * τ.im) := by ring
          rw [habs, hexp, pow_one]; apply le_of_eq; ring
        have h2 : Summable (fun r : ℤ => Real.exp (-2 * π * (4 * (r : ℝ) ^ 2) * τ.im)) := by
          have := summable_abs_shift_pow_mul_exp 0 0 h8
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) this
          simp only [add_zero, pow_zero, one_mul]; apply le_of_eq; congr 1; ring
        refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => by positivity)
          (fun _ => by positivity)) fun ⟨j, r⟩ => ?_
        rw [norm_mul, norm_mul, Complex.norm_exp,
          show (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) =
            (((4 * (j : ℝ) + 1) ^ 2 + 4 * (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          re_two_pi_I_mul_real, UpperHalfPlane.coe_im]
        have hsgn_norm : ‖(sgn r : ℂ)‖ = 1 := by dsimp [sgn]; split_ifs <;> simp
        have hsp : -2 * π * ((4 * (j : ℝ) + 1) ^ 2 + 4 * (r : ℝ) ^ 2) * τ.im =
            -2 * π * ((4 * (j : ℝ) + 1) ^ 2) * τ.im + -2 * π * (4 * (r : ℝ) ^ 2) * τ.im := by ring
        rw [hsgn_norm, mul_one, hsp, Real.exp_add,
          show ((4 * j + 1 : ℤ) : ℂ) = ((4 * (j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        apply le_of_eq; ring
      have hs_odd : Summable (fun q : ℤ × ℤ =>
          (2 * (q.2 : ℂ)) *
            cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ)) := by
        have h1 : Summable (fun j : ℤ => Real.exp (-2 * π * ((4 * j + 1 : ℝ) ^ 2) * τ.im)) := by
          have := summable_abs_shift_pow_mul_exp (1 / 4) 0 h32
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) this
          simp only [pow_zero, one_mul]; apply le_of_eq; congr 1; ring
        have h2 : Summable (fun r : ℤ => 2 * |(r : ℝ)| * Real.exp (-2 * π * (4 * (r : ℝ) ^ 2) * τ.im)) := by
          have := (summable_abs_shift_pow_mul_exp 0 1 h8).mul_left 2
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) this
          simp only [add_zero, pow_one]
          have hex : -2 * π * (4 * (r : ℝ) ^ 2) * τ.im = -π * (r : ℝ) ^ 2 * (8 * τ.im) := by ring
          rw [hex]; apply le_of_eq; ring
        refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => by positivity)
          (fun _ => by positivity)) fun ⟨j, r⟩ => ?_
        rw [norm_mul, norm_mul, Complex.norm_exp,
          show (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) =
            (((4 * (j : ℝ) + 1) ^ 2 + 4 * (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          re_two_pi_I_mul_real, UpperHalfPlane.coe_im]
        have hsp : -2 * π * ((4 * (j : ℝ) + 1) ^ 2 + 4 * (r : ℝ) ^ 2) * τ.im =
            -2 * π * ((4 * (j : ℝ) + 1) ^ 2) * τ.im + -2 * π * (4 * (r : ℝ) ^ 2) * τ.im := by ring
        rw [hsp, Real.exp_add, show ‖(2 : ℂ)‖ = 2 by norm_num,
          show (r : ℂ) = ((r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        apply le_of_eq; ring
      have hsplit_add : (fun q : ℤ × ℤ =>
          (((4 * q.1 + 1 : ℤ) : ℂ) * (sgn q.2 : ℂ) + 2 * (q.2 : ℂ)) *
            cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ)) =
          (fun q : ℤ × ℤ =>
            (((4 * q.1 + 1 : ℤ) : ℂ) * (sgn q.2 : ℂ)) *
              cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ) +
            (2 * (q.2 : ℂ)) *
              cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ)) := by
        ext q; ring
      rw [hsplit_add, hs_main.tsum_add hs_odd]
      have hodd_zero : (∑' q : ℤ × ℤ, (2 * (q.2 : ℂ)) *
          cexp (2 * π * I * (((4 * q.1 + 1) ^ 2 + 4 * q.2 ^ 2 : ℤ) : ℂ) * τ)) = 0 := by
        apply complex_eq_zero_of_eq_neg
        let flip : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
        rw [← tsum_neg, ← flip.tsum_eq]
        refine tsum_congr fun ⟨j, r⟩ => ?_
        simp only [flip, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply, Prod.map_apply,
          Int.cast_neg, neg_sq]
        ring
      rw [hodd_zero, add_zero]
      rw [fCM_apply, four_mul_shThetaDeriv_quarter_32 τ.2, shTheta_sub_half_32 τ.2]
      rw [tsum_mul_tsum_of_summable_norm (summable_cm_k τ) (summable_cm_r_sign τ)]
      refine tsum_congr fun ⟨j, r⟩ => ?_
      have hsgnC : (sgn r : ℂ) = if Even r then 1 else -1 := by dsimp [sgn]; split_ifs <;> simp
      rw [hsgnC, show 2 * π * I * (((4 * j + 1) ^ 2 + 4 * r ^ 2 : ℤ) : ℂ) * τ =
          2 * π * I * (((4 * j + 1) ^ 2 : ℤ) : ℂ) * τ + 2 * π * I * ((4 * r ^ 2 : ℤ) : ℂ) * τ by
        push_cast; ring, Complex.exp_add]
      ring
    have hL : (∑' q : ℤ × ℤ, F (toPair (Sum.inl q))) = fCM τ := by
      simpa using hhalf true
    have hR : (∑' q : ℤ × ℤ, F (toPair (Sum.inr q))) = fCM τ := by
      simpa using hhalf false
    rw [hL, hR]
    ring
  calc 4 * (τ : ℂ) ^ 2 * (-2 * ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ)) *
        (2 * ∑' m : ℤ, cexp (π * I * ((2 * m + 1) ^ 2 : ℤ) * τ))
      = -16 * (τ : ℂ) ^ 2 * ((∑' k : ℤ, ((4 * k + 1 : ℤ) : ℂ) * cexp (π * I * ((4 * k + 1) ^ 2 : ℤ) * τ)) *
        (∑' m : ℤ, cexp (π * I * ((2 * m + 1) ^ 2 : ℤ) * τ))) := by ring
    _ = -16 * (τ : ℂ) ^ 2 * (2 * fCM τ) := by rw [hrot]
    _ = -32 * (τ : ℂ) ^ 2 * fCM τ := by ring

/-! ### Positivity of `fCM(I * t)` for all `t > 0` and non-vanishing `L(fCM, 1) ≠ 0` -/

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -(n : ℤ) - 1
  invFun := fun k => if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k - 1).toNat
  left_inv := by
    rintro (n | n)
    · dsimp only; split_ifs with h
      · simp
      · exfalso; omega
    · dsimp only; split_ifs with h
      · exfalso; omega
      · congr 1; omega
  right_inv := by
    intro k
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

private def natEvenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl j => 2 * j
    | Sum.inr j => 2 * j + 1
  invFun := fun m => if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  left_inv := by
    rintro (j | j)
    · dsimp only; split_ifs with h
      · congr 1; omega
      · exfalso; omega
    · dsimp only; split_ifs with h
      · exfalso; omega
      · congr 1; omega
  right_inv := by
    intro m
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

private lemma tsum_int_natSumNat {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n : ℤ) - 1)) := by
  rw [← natSumNatEquivInt.tsum_eq]
  have hse : Summable (f ∘ natSumNatEquivInt) := natSumNatEquivInt.summable_iff.mpr hf
  exact (hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)

private lemma tsum_nat_even_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) := by
  rw [← natEvenOddEquiv.tsum_eq]
  have hse : Summable (f ∘ natEvenOddEquiv) := natEvenOddEquiv.summable_iff.mpr hf
  exact (hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)

/-- Positivity on the common domain needed for the two Fricke involutions. -/
lemma factor1_real_pos {t : ℝ} (ht : 1 / 8 ≤ t) :
    0 < ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℝ) * Real.exp (-2 * π * ((4 * k + 1 : ℝ) ^ 2) * t) := by
  let F : ℤ → ℝ := fun k => ((4 * k + 1 : ℤ) : ℝ) * Real.exp (-2 * π * ((4 * k + 1 : ℝ) ^ 2) * t)
  have hs : Summable F := by
    have h0 : 0 < 32 * t := by linarith only [ht]
    have := (summable_abs_shift_pow_mul_exp (1 / 4) 1 h0).mul_left 4
    refine Summable.of_norm_bounded this fun k => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |((4 * k + 1 : ℤ) : ℝ)| = 4 * |(k : ℝ) + 1 / 4| := by
      rw [show ((4 * k + 1 : ℤ) : ℝ) = 4 * ((k : ℝ) + 1 / 4) by push_cast; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hexp : -2 * π * ((4 * k + 1 : ℝ) ^ 2) * t = -π * ((k : ℝ) + 1 / 4) ^ 2 * (32 * t) := by ring
    rw [habs, hexp, pow_one]; apply le_of_eq; ring
  have hsL : Summable (fun n : ℕ => F (n : ℤ)) :=
    hs.comp_injective Nat.cast_injective
  have hsR : Summable (fun n : ℕ => F (-(n : ℤ) - 1)) :=
    hs.comp_injective (fun a b h => by omega)
  change 0 < ∑' k : ℤ, F k
  rw [tsum_int_natSumNat hs, ← hsL.tsum_add hsR]
  have hpair_pos : ∀ n : ℕ, 0 < F (n : ℤ) + F (-(n : ℤ) - 1) := by
    intro n
    dsimp only [F]
    have h1 : ((4 * (-(n : ℤ) - 1) + 1 : ℤ) : ℝ) = -((4 * (n : ℝ) + 3)) := by push_cast; ring
    have h2 : ((4 * (n : ℤ) + 1 : ℤ) : ℝ) = 4 * (n : ℝ) + 1 := by push_cast; ring
    have hsq1 : ((4 * (((n : ℤ) : ℝ)) + 1) ^ 2) = (4 * (n : ℝ) + 1) ^ 2 := by push_cast; rfl
    have hsq2 : ((4 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1) ^ 2) = (4 * (n : ℝ) + 3) ^ 2 := by push_cast; ring
    rw [h1, h2, hsq1, hsq2]
    have hdiff : -2 * π * (4 * (n : ℝ) + 3) ^ 2 * t =
        -2 * π * (4 * (n : ℝ) + 1) ^ 2 * t - 2 * π * (16 * (n : ℝ) + 8) * t := by ring
    rw [hdiff, sub_eq_add_neg, Real.exp_add]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hexp_gt : 3 < Real.exp (2 * π * (16 * (n : ℝ) + 8) * t) := by
      have hpi : 3 < π := Real.pi_gt_three
      have hpt : (3 / 8 : ℝ) < π * t := by nlinarith only [ht, hpi]
      have harg : 6 < 2 * π * (16 * (n : ℝ) + 8) * t := by
        have hstep : 2 * π * (16 * (n : ℝ) + 8) * t = (π * t) * (32 * (n : ℝ) + 16) := by ring
        rw [hstep]
        nlinarith only [hpt, hn]
      linarith only [harg, Real.add_one_le_exp (2 * π * (16 * (n : ℝ) + 8) * t)]
    have hrat : (4 * (n : ℝ) + 3) * Real.exp (-(2 * π * (16 * (n : ℝ) + 8) * t)) < 4 * (n : ℝ) + 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      nlinarith only [hexp_gt, hn]
    have hepos : 0 < Real.exp (-2 * π * (4 * (n : ℝ) + 1) ^ 2 * t) := Real.exp_pos _
    have hfactor : (4 * (n : ℝ) + 1) * Real.exp (-2 * π * (4 * (n : ℝ) + 1) ^ 2 * t) +
        -(4 * (n : ℝ) + 3) * (Real.exp (-2 * π * (4 * (n : ℝ) + 1) ^ 2 * t) *
          Real.exp (-(2 * π * (16 * (n : ℝ) + 8) * t))) =
        ((4 * (n : ℝ) + 1) - (4 * (n : ℝ) + 3) * Real.exp (-(2 * π * (16 * (n : ℝ) + 8) * t))) *
          Real.exp (-2 * π * (4 * (n : ℝ) + 1) ^ 2 * t) := by ring
    rw [hfactor]
    exact mul_pos (by linarith only [hrat]) hepos
  exact Summable.tsum_pos (hsL.add hsR) (fun n => (hpair_pos n).le) 0 (hpair_pos 0)

private lemma factor2_real_pos {t : ℝ} (ht : 1 / 6 ≤ t) :
    0 < ∑' r : ℤ, (if Even r then (1 : ℝ) else -1) * Real.exp (-2 * π * (4 * (r : ℝ) ^ 2) * t) := by
  let G : ℤ → ℝ := fun r => (if Even r then (1 : ℝ) else -1) * Real.exp (-2 * π * (4 * (r : ℝ) ^ 2) * t)
  have hs : Summable G := by
    have h0 : 0 < 8 * t := by linarith only [ht]
    have := summable_abs_shift_pow_mul_exp 0 0 h0
    refine Summable.of_norm_bounded this fun r => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hs1 : |if Even r then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [hs1, one_mul, add_zero, pow_zero, one_mul]
    apply le_of_eq; congr 1; ring
  have hsL : Summable (fun n : ℕ => G (n : ℤ)) :=
    hs.comp_injective Nat.cast_injective
  have hsym : ∑' r : ℤ, G r = 1 + 2 * ∑' m : ℕ, G ((m + 1 : ℕ) : ℤ) := by
    rw [tsum_int_natSumNat hs, hsL.tsum_eq_zero_add]
    have h0 : G 0 = 1 := by simp [G]
    have hneg : (∑' n : ℕ, G (-(n : ℤ) - 1)) = ∑' m : ℕ, G ((m + 1 : ℕ) : ℤ) := by
      refine tsum_congr fun n => ?_
      dsimp only [G]
      have harg : (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [harg]
      simp only [even_neg]
      apply congrArg₂ (· * ·) rfl
      apply congrArg Real.exp
      push_cast; ring
    rw [Nat.cast_zero, h0, hneg]; ring
  change 0 < ∑' r : ℤ, G r
  rw [hsym]
  have hs_shift : Summable (fun m : ℕ => G ((m + 1 : ℕ) : ℤ)) :=
    hs.comp_injective (fun a b h => by omega)
  rw [hs_shift.tsum_eq_zero_add]
  have hfirst : G ((0 + 1 : ℕ) : ℤ) = -Real.exp (-8 * π * t) := by
    dsimp only [G]
    have hne : ¬ Even (1 : ℤ) := by decide
    simp only [Nat.cast_one, zero_add, hne, ↓reduceIte,
      Int.cast_one, one_pow, mul_one, neg_one_mul]
    congr 2; ring
  rw [hfirst]
  have htail_nonneg : 0 ≤ ∑' m : ℕ, G ((m + 1 + 1 : ℕ) : ℤ) := by
    let H : ℕ → ℝ := fun m => G ((m + 1 + 1 : ℕ) : ℤ)
    have hst : Summable H := hs.comp_injective (fun a b h => by omega)
    have hsE : Summable (fun j : ℕ => H (2 * j)) :=
      hst.comp_injective (fun a b h => by omega)
    have hsO : Summable (fun j : ℕ => H (2 * j + 1)) :=
      hst.comp_injective (fun a b h => by omega)
    change 0 ≤ ∑' m : ℕ, H m
    rw [tsum_nat_even_odd hst, ← hsE.tsum_add hsO]
    refine tsum_nonneg fun j => ?_
    dsimp only [H, G]
    have hEv : Even (((2 * j + 1 + 1 : ℕ) : ℤ)) := ⟨(j + 1 : ℤ), by push_cast; ring⟩
    have hOd : ¬ Even (((2 * j + 1 + 1 + 1 : ℕ) : ℤ)) := by
      rintro ⟨u, hu⟩; push_cast at hu; omega
    simp only [hEv, hOd, ↓reduceIte, one_mul, neg_one_mul]
    have hle : -2 * π * (4 * ((((2 * j + 1 + 1 + 1 : ℕ) : ℤ) : ℝ) ^ 2)) * t ≤
        -2 * π * (4 * ((((2 * j + 1 + 1 : ℕ) : ℤ) : ℝ) ^ 2)) * t := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hpi : 0 < π := Real.pi_pos
      have htpos : 0 < t := by linarith only [ht]
      have hdiff : -2 * π * (4 * ((((2 * j + 1 + 1 : ℕ) : ℤ) : ℝ) ^ 2)) * t -
          (-2 * π * (4 * ((((2 * j + 1 + 1 + 1 : ℕ) : ℤ) : ℝ) ^ 2)) * t) =
          (8 * π * t) * (4 * (j : ℝ) + 5) := by push_cast; ring
      have hnn : 0 ≤ (8 * π * t) * (4 * (j : ℝ) + 5) := by positivity
      linarith only [hdiff, hnn]
    linarith only [Real.exp_le_exp.mpr hle]
  have hexp_lt : 2 * Real.exp (-8 * π * t) < 1 := by
    rw [show -8 * π * t = -(8 * π * t) by ring, Real.exp_neg,
      show 2 * (Real.exp (8 * π * t))⁻¹ = 2 / Real.exp (8 * π * t) by ring,
      div_lt_one (Real.exp_pos _)]
    have hpi : 3 < π := Real.pi_gt_three
    have h8pt : 4 < 8 * π * t := by nlinarith only [ht, hpi]
    linarith only [h8pt, Real.add_one_le_exp (8 * π * t)]
  linarith only [htail_nonneg, hexp_lt]

lemma fCM_I_mul_eq_ofReal_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ fCM (UpperHalfPlane.ofComplex (I * t)) = (r : ℂ) := by
  have hge : ∀ s : ℝ, 1 / 6 ≤ s →
      ∃ r : ℝ, 0 < r ∧ fCM (UpperHalfPlane.ofComplex (I * s)) = (r : ℂ) := by
    intro s hs
    have hspos : 0 < s := by linarith
    have him : 0 < (I * (s : ℂ)).im := by simp [hspos]
    let r1 : ℝ := ∑' k : ℤ, ((4 * k + 1 : ℤ) : ℝ) * Real.exp (-2 * π * ((4 * k + 1 : ℝ) ^ 2) * s)
    let r2 : ℝ := ∑' m : ℤ, (if Even m then (1 : ℝ) else -1) * Real.exp (-2 * π * (4 * (m : ℝ) ^ 2) * s)
    refine ⟨r1 * r2, mul_pos (factor1_real_pos (by linarith : 1 / 8 ≤ s)) (factor2_real_pos hs), ?_⟩
    rw [fCM_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
      four_mul_shThetaDeriv_quarter_32 him, shTheta_sub_half_32 him, Complex.ofReal_mul]
    apply congrArg₂ (· * ·)
    · rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      apply congrArg₂ (· * ·)
      · push_cast; rfl
      · apply congrArg Complex.exp; push_cast; ring_nf; rw [I_sq]; ring
    · rw [Complex.ofReal_tsum]
      refine tsum_congr fun m => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      apply congrArg₂ (· * ·)
      · split_ifs <;> simp
      · apply congrArg Complex.exp; push_cast; ring_nf; rw [I_sq]; ring
  rcases le_or_gt (1 / 6 : ℝ) t with hbig | hsmall
  · exact hge t hbig
  · have hinv : 1 / 6 ≤ 1 / (32 * t) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    obtain ⟨r, hrpos, hr⟩ := hge (1 / (32 * t)) hinv
    have hfr := fCM_fricke (UpperHalfPlane.ofComplex (I * t))
    have himt : 0 < (I * (t : ℂ)).im := by simp [ht]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos himt] at hfr
    have heq_arg : -1 / (32 * (I * (t : ℂ))) = I * ((1 / (32 * t) : ℝ) : ℂ) := by
      push_cast
      have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      field_simp [htne, I_ne_zero]
      rw [I_sq]
    rw [heq_arg, hr] at hfr
    have h32t : -32 * (I * (t : ℂ)) ^ 2 = ((32 * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [h32t] at hfr
    refine ⟨r / (32 * t ^ 2), div_pos hrpos (by positivity), ?_⟩
    have hne : ((32 * t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    rw [Complex.ofReal_div, hfr, mul_div_cancel_left₀ _ hne,
      UpperHalfPlane.ofComplex_apply_of_im_pos himt]

/-- The central L-value `L(fCM, 1)` of the congruent number curve `E₁` is nonzero (in fact positive). -/
theorem L_fCM_one_ne_zero : ModularForm.L (by norm_num : (0 : ℤ) < 2) fCM 1 ≠ 0 := by
  have hk : (0 : ℤ) < 2 := by norm_num
  rw [ModularForm.L]
  refine mul_ne_zero ?_ ?_
  · rw [CuspForm.Λ_eq_mellin]
    have hmellin : mellin (fun t : ℝ => fCM (UpperHalfPlane.ofComplex (I * t))) 1 =
        ∫ t : ℝ in Set.Ioi (0 : ℝ), fCM (UpperHalfPlane.ofComplex (I * t)) := by
      simp [mellin]
    rw [hmellin]
    have hint : MeasureTheory.IntegrableOn
        (fun t : ℝ => fCM (UpperHalfPlane.ofComplex (I * t))) (Set.Ioi 0) := by
      have hm : MellinConvergent (fun t : ℝ => fCM (UpperHalfPlane.ofComplex (I * t))) 1 :=
        ((CuspForm.isStrongFEPair hk fCM).hasMellin 1).1
      simpa [MellinConvergent] using hm
    have hre_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => (fCM (UpperHalfPlane.ofComplex (I * t))).re) (Set.Ioi 0) :=
      Complex.reCLM.integrable_comp hint
    have hre_pos : 0 < ∫ t : ℝ in Set.Ioi (0 : ℝ), (fCM (UpperHalfPlane.ofComplex (I * t))).re := by
      have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < (fCM (UpperHalfPlane.ofComplex (I * t))).re := by
        intro t ht
        obtain ⟨r, hrpos, hr⟩ := fCM_I_mul_eq_ofReal_pos ht
        rw [hr, Complex.ofReal_re]; exact hrpos
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hpos t ht).le)
        hre_int]
      have hsupp : Function.support (fun t : ℝ => (fCM (UpperHalfPlane.ofComplex (I * t))).re) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
        ext t; simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro ht; exact (hpos t ht).ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    intro h0
    have hre0 : (∫ t : ℝ in Set.Ioi (0 : ℝ), fCM (UpperHalfPlane.ofComplex (I * t))).re = 0 := by
      rw [h0, Complex.zero_re]
    have hcomm : (∫ t : ℝ in Set.Ioi (0 : ℝ), fCM (UpperHalfPlane.ofComplex (I * t))).re =
        ∫ t : ℝ in Set.Ioi (0 : ℝ), (fCM (UpperHalfPlane.ofComplex (I * t))).re :=
      (Complex.reCLM.integral_comp_comm hint).symm
    linarith
  · rw [div_ne_zero_iff]
    refine ⟨two_ne_zero, ?_⟩
    rw [Gammaℂ]
    have hpi : (2 * (π : ℂ)) ^ (-(1 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_neg_one]; exact inv_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) (by simp [Complex.Gamma_one])

end Conjectures.MathEncyclopedia.TunnellConverseOdd
