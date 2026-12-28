import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

open Complex ModularForm SlashInvariantForm Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-! ### Shifted 1D Jacobi theta functions with characteristics `(a, b)` -/

/-- Shifted theta function `∑_{n ∈ ℤ} exp(π i (n + a)^2 τ + 2 π i (n + a) b)`. -/
noncomputable def shTheta (a b : ℝ) (τ : ℂ) : ℂ :=
  cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * (b : ℂ)) *
    jacobiTheta₂ ((a : ℂ) * τ + (b : ℂ)) τ

/-- Shifted theta derivative `∑_{n ∈ ℤ} (n + a) exp(π i (n + a)^2 τ + 2 π i (n + a) b)`. -/
noncomputable def shThetaDeriv (a b : ℝ) (τ : ℂ) : ℂ :=
  cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * (b : ℂ)) *
    ((1 / (2 * π * I)) * jacobiTheta₂' ((a : ℂ) * τ + (b : ℂ)) τ +
      (a : ℂ) * jacobiTheta₂ ((a : ℂ) * τ + (b : ℂ)) τ)

/-- The `n`-th summand of `shTheta a b τ`. -/
noncomputable def shThetaTerm (a b : ℝ) (τ : ℂ) (n : ℤ) : ℂ :=
  cexp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b)

/-- The `n`-th summand of `shThetaDeriv a b τ`. -/
noncomputable def shThetaDerivTerm (a b : ℝ) (τ : ℂ) (n : ℤ) : ℂ :=
  ((n : ℂ) + a) * shThetaTerm a b τ n

lemma shThetaTerm_eq (a b : ℝ) (τ : ℂ) (n : ℤ) :
    shThetaTerm a b τ n =
      cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * (b : ℂ)) *
        jacobiTheta₂_term n ((a : ℂ) * τ + (b : ℂ)) τ := by
  unfold shThetaTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

lemma shThetaDerivTerm_eq (a b : ℝ) (τ : ℂ) (n : ℤ) :
    shThetaDerivTerm a b τ n =
      cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * (b : ℂ)) *
        ((1 / (2 * π * I)) * jacobiTheta₂'_term n ((a : ℂ) * τ + (b : ℂ)) τ +
          (a : ℂ) * jacobiTheta₂_term n ((a : ℂ) * τ + (b : ℂ)) τ) := by
  unfold shThetaDerivTerm shThetaTerm jacobiTheta₂'_term jacobiTheta₂_term
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this, I_ne_zero]
  have h1 : (1 / (2 * π * I)) * (2 * π * I * (n : ℂ) * cexp (2 * π * I * ↑n * (↑a * τ + ↑b) +
      π * I * ↑n ^ 2 * τ)) + (a : ℂ) * cexp (2 * π * I * ↑n * (↑a * τ + ↑b) + π * I * ↑n ^ 2 * τ) =
      ((n : ℂ) + a) * cexp (2 * π * I * ↑n * (↑a * τ + ↑b) + π * I * ↑n ^ 2 * τ) := by
    field_simp [hpi]
  rw [h1, ← mul_assoc, mul_comm (cexp _) ((n : ℂ) + a), mul_assoc ((n : ℂ) + a), ← Complex.exp_add]
  congr 2
  ring

lemma hasSum_shThetaTerm (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (shThetaTerm a b τ) (shTheta a b τ) := by
  have h := (hasSum_jacobiTheta₂_term ((a : ℂ) * τ + (b : ℂ)) hτ).mul_left
    (cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * (b : ℂ)))
  exact h.congr_fun fun n => shThetaTerm_eq a b τ n

lemma shTheta_eq_tsum (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta a b τ = ∑' n : ℤ, shThetaTerm a b τ n :=
  (hasSum_shThetaTerm a b hτ).tsum_eq.symm

lemma hasSum_shThetaDerivTerm (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (shThetaDerivTerm a b τ) (shThetaDeriv a b τ) := by
  have h1 := (hasSum_jacobiTheta₂'_term ((a : ℂ) * τ + (b : ℂ)) hτ).mul_left (1 / (2 * π * I))
  have h2 := (hasSum_jacobiTheta₂_term ((a : ℂ) * τ + (b : ℂ)) hτ).mul_left (a : ℂ)
  have h := (h1.add h2).mul_left
    (cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * (b : ℂ)))
  exact h.congr_fun fun n => shThetaDerivTerm_eq a b τ n

lemma shThetaDeriv_eq_tsum (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shThetaDeriv a b τ = ∑' n : ℤ, shThetaDerivTerm a b τ n :=
  (hasSum_shThetaDerivTerm a b hτ).tsum_eq.symm

lemma norm_shThetaTerm (a b : ℝ) (τ : ℂ) (n : ℤ) :
    ‖shThetaTerm a b τ n‖ = Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  unfold shThetaTerm
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, sq, Complex.mul_im, Complex.add_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-! ### Shift, negation, T-transformation, and S-transformation -/

private lemma cexp_two_pi_I_int (k : ℤ) : cexp (2 * π * I * (k : ℂ)) = 1 := by
  rw [show 2 * π * I * (k : ℂ) = (k : ℂ) * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma shTheta_add_int (a b : ℝ) (m k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta (a + m) (b + k) τ = cexp (2 * π * I * (a : ℂ) * (k : ℂ)) * shTheta a b τ := by
  rw [shTheta_eq_tsum _ _ hτ, shTheta_eq_tsum a b hτ, ← tsum_mul_left]
  rw [← (Equiv.addRight (-m)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, shThetaTerm, ← Complex.exp_add]
  have hna : ((↑(n + -m) : ℂ) + ↑(a + (m : ℝ))) = (n : ℂ) + a := by push_cast; ring
  rw [hna]
  have hexp : π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * ↑(b + (k : ℝ)) =
      (2 * π * I * (a : ℂ) * (k : ℂ) +
        (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b)) +
      2 * π * I * ((n * k : ℤ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.exp_add, cexp_two_pi_I_int, mul_one]

lemma shThetaDeriv_add_int (a b : ℝ) (m k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    shThetaDeriv (a + m) (b + k) τ =
      cexp (2 * π * I * (a : ℂ) * (k : ℂ)) * shThetaDeriv a b τ := by
  rw [shThetaDeriv_eq_tsum _ _ hτ, shThetaDeriv_eq_tsum a b hτ, ← tsum_mul_left]
  rw [← (Equiv.addRight (-m)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, shThetaDerivTerm, shThetaTerm]
  have hna : ((↑(n + -m) : ℂ) + ↑(a + (m : ℝ))) = (n : ℂ) + a := by push_cast; ring
  rw [hna, ← mul_assoc, mul_comm (cexp _) ((n : ℂ) + a), mul_assoc ((n : ℂ) + a), ← Complex.exp_add]
  apply congrArg (((n : ℂ) + a) * ·)
  have hexp : π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * ↑(b + (k : ℝ)) =
      (2 * π * I * (a : ℂ) * (k : ℂ) +
        (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b)) +
      2 * π * I * ((n * k : ℤ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.exp_add, cexp_two_pi_I_int, mul_one]

lemma shTheta_neg (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta (-a) (-b) τ = shTheta a b τ := by
  rw [shTheta_eq_tsum _ _ hτ, shTheta_eq_tsum a b hτ, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, shThetaTerm]
  apply congrArg Complex.exp
  push_cast
  ring

lemma shThetaDeriv_neg (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shThetaDeriv (-a) (-b) τ = -shThetaDeriv a b τ := by
  rw [shThetaDeriv_eq_tsum _ _ hτ, shThetaDeriv_eq_tsum a b hτ, ← tsum_neg,
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, shThetaDerivTerm, shThetaTerm]
  have h1 : (↑(-n) : ℂ) + ↑(-a) = -((n : ℂ) + a) := by push_cast; ring
  rw [h1, neg_mul]
  apply congrArg (fun z => -(((n : ℂ) + a) * Complex.exp z))
  push_cast
  ring

private lemma int_sq_sub_self_even (n : ℤ) : ∃ k : ℤ, n ^ 2 - n = 2 * k := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

lemma shThetaTerm_add_one (a b : ℝ) (τ : ℂ) (n : ℤ) :
    shThetaTerm a b (τ + 1) n =
      cexp (-π * I * ((a : ℂ) ^ 2 + a)) * shThetaTerm a (b + a + 1 / 2) τ n := by
  unfold shThetaTerm
  rw [← Complex.exp_add]
  obtain ⟨k, hk⟩ := int_sq_sub_self_even n
  have hnsq : (n : ℂ) ^ 2 = (n : ℂ) + 2 * (k : ℂ) := by
    have : n ^ 2 = n + 2 * k := by linarith
    exact_mod_cast this
  have hcast : ((b + a + 1 / 2 : ℝ) : ℂ) = (b : ℂ) + (a : ℂ) + 1 / 2 := by push_cast; rfl
  rw [hcast]
  have hexp : π * I * ((n : ℂ) + a) ^ 2 * (τ + 1) + 2 * π * I * ((n : ℂ) + a) * b =
      (-π * I * ((a : ℂ) ^ 2 + a) +
        (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * (b + a + 1 / 2))) +
      2 * π * I * (k : ℂ) := by
    calc π * I * ((n : ℂ) + a) ^ 2 * (τ + 1) + 2 * π * I * ((n : ℂ) + a) * b
        = π * I * ((n : ℂ) + a) ^ 2 * τ + π * I * (n : ℂ) ^ 2 +
          2 * π * I * (n : ℂ) * a + π * I * (a : ℂ) ^ 2 + 2 * π * I * ((n : ℂ) + a) * b := by ring
      _ = π * I * ((n : ℂ) + a) ^ 2 * τ + π * I * ((n : ℂ) + 2 * (k : ℂ)) +
          2 * π * I * (n : ℂ) * a + π * I * (a : ℂ) ^ 2 + 2 * π * I * ((n : ℂ) + a) * b := by
            rw [hnsq]
      _ = _ := by ring
  rw [hexp, Complex.exp_add, cexp_two_pi_I_int, mul_one]

lemma shTheta_add_one (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta a b (τ + 1) = cexp (-π * I * ((a : ℂ) ^ 2 + a)) * shTheta a (b + a + 1 / 2) τ := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  rw [shTheta_eq_tsum _ _ hτ1, shTheta_eq_tsum _ _ hτ, ← tsum_mul_left]
  exact tsum_congr (shThetaTerm_add_one a b τ)

lemma shThetaDeriv_add_one (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shThetaDeriv a b (τ + 1) =
      cexp (-π * I * ((a : ℂ) ^ 2 + a)) * shThetaDeriv a (b + a + 1 / 2) τ := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  rw [shThetaDeriv_eq_tsum _ _ hτ1, shThetaDeriv_eq_tsum _ _ hτ, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold shThetaDerivTerm
  rw [shThetaTerm_add_one a b τ n]
  ring

private lemma inv_neg_I_mul_cpow_half {τ : ℂ} (hτ : 0 < τ.im) :
    1 / (-I * (-1 / τ)) ^ (1 / 2 : ℂ) = (-I * τ) ^ (1 / 2 : ℂ) := by
  have hτne : τ ≠ 0 := by intro h; simp [h] at hτ
  have hwre : 0 < (-I * τ).re := by simp [hτ]
  have harg : (-I * τ).arg ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith
  have heq : -I * (-1 / τ) = (-I * τ)⁻¹ := by
    field_simp [hτne]
    simp
  rw [heq, Complex.inv_cpow_eq_ite, ite_eq_right harg, one_div, inv_inv]

lemma shTheta_S (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shTheta a b (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (a : ℂ) * (b : ℂ)) * shTheta b (-a) τ := by
  have hτne : τ ≠ 0 := by intro h; simp [h] at hτ
  unfold shTheta
  rw [jacobiTheta₂_functional_equation ((a : ℂ) * (-1 / τ) + b) (-1 / τ)]
  have h1 : ((a : ℂ) * (-1 / τ) + b) / (-1 / τ) = -((b : ℂ) * τ + (-a : ℂ)) := by
    field_simp [hτne]; ring
  have h2 : (-1 : ℂ) / (-1 / τ) = τ := by field_simp [hτne]
  rw [h1, h2, jacobiTheta₂_neg_left, inv_neg_I_mul_cpow_half hτ]
  push_cast
  have hexp : cexp (π * I * (a : ℂ) ^ 2 * (-1 / τ) + 2 * π * I * a * b) *
      cexp (-π * I * ((a : ℂ) * (-1 / τ) + b) ^ 2 / (-1 / τ)) =
      cexp (2 * π * I * a * b) *
        cexp (π * I * (b : ℂ) ^ 2 * τ + 2 * π * I * b * (-a : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hτne]
    ring
  calc cexp (π * I * ↑a ^ 2 * (-1 / τ) + 2 * π * I * ↑a * ↑b) *
        ((-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ)) *
          jacobiTheta₂ (↑b * τ + -↑a) τ)
      = (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (π * I * ↑a ^ 2 * (-1 / τ) + 2 * π * I * ↑a * ↑b) *
            cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ))) *
          jacobiTheta₂ (↑b * τ + -↑a) τ := by ring
    _ = (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (2 * π * I * ↑a * ↑b) *
            cexp (π * I * ↑b ^ 2 * τ + 2 * π * I * ↑b * -↑a)) *
          jacobiTheta₂ (↑b * τ + -↑a) τ := by rw [hexp]
    _ = _ := by ring

lemma shThetaDeriv_S (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    shThetaDeriv a b (-1 / τ) =
      τ * (-I * τ) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (a : ℂ) * (b : ℂ)) * shThetaDeriv b (-a) τ := by
  have hτne : τ ≠ 0 := by intro h; simp [h] at hτ
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this, I_ne_zero]
  unfold shThetaDeriv
  rw [jacobiTheta₂'_functional_equation ((a : ℂ) * (-1 / τ) + b) (-1 / τ),
    jacobiTheta₂_functional_equation ((a : ℂ) * (-1 / τ) + b) (-1 / τ)]
  have h1 : ((a : ℂ) * (-1 / τ) + b) / (-1 / τ) = -((b : ℂ) * τ + (-a : ℂ)) := by
    field_simp [hτne]; ring
  have h2 : (-1 : ℂ) / (-1 / τ) = τ := by field_simp [hτne]
  rw [h1, h2, jacobiTheta₂'_neg_left, jacobiTheta₂_neg_left, inv_neg_I_mul_cpow_half hτ]
  push_cast
  have hexp : cexp (π * I * (a : ℂ) ^ 2 * (-1 / τ) + 2 * π * I * a * b) *
      cexp (-π * I * ((a : ℂ) * (-1 / τ) + b) ^ 2 / (-1 / τ)) =
      cexp (2 * π * I * a * b) *
        cexp (π * I * (b : ℂ) ^ 2 * τ + 2 * π * I * b * (-a : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hτne]
    ring
  have hinner :
      (1 / (2 * π * I)) * ((-I * τ) ^ (1 / 2 : ℂ) *
        cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ)) / (-1 / τ) *
        (-jacobiTheta₂' (↑b * τ + -↑a) τ -
          2 * π * I * (↑a * (-1 / τ) + ↑b) * jacobiTheta₂ (↑b * τ + -↑a) τ)) +
      ↑a * ((-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ)) *
        jacobiTheta₂ (↑b * τ + -↑a) τ) =
      τ * (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ)) *
        ((1 / (2 * π * I)) * jacobiTheta₂' (↑b * τ + -↑a) τ +
          ↑b * jacobiTheta₂ (↑b * τ + -↑a) τ) := by
    field_simp [hτne, hpi]
    ring
  rw [hinner]
  calc cexp (π * I * ↑a ^ 2 * (-1 / τ) + 2 * π * I * ↑a * ↑b) *
        (τ * (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ)) *
          ((1 / (2 * π * I)) * jacobiTheta₂' (↑b * τ + -↑a) τ +
            ↑b * jacobiTheta₂ (↑b * τ + -↑a) τ))
      = τ * (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (π * I * ↑a ^ 2 * (-1 / τ) + 2 * π * I * ↑a * ↑b) *
            cexp (-π * I * (↑a * (-1 / τ) + ↑b) ^ 2 / (-1 / τ))) *
          ((1 / (2 * π * I)) * jacobiTheta₂' (↑b * τ + -↑a) τ +
            ↑b * jacobiTheta₂ (↑b * τ + -↑a) τ) := by ring
    _ = τ * (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (2 * π * I * ↑a * ↑b) *
            cexp (π * I * ↑b ^ 2 * τ + 2 * π * I * ↑b * -↑a)) *
          ((1 / (2 * π * I)) * jacobiTheta₂' (↑b * τ + -↑a) τ +
            ↑b * jacobiTheta₂ (↑b * τ + -↑a) τ) := by rw [hexp]
    _ = _ := by ring

/-! ### Weight-2 product `shThetaProd` and universal `SL(2, ℤ)` transformation -/

/-- Weight-2 product `ϑ'_{a,b}(τ) · ϑ_{c,d}(τ)` on the upper half-plane. -/
noncomputable def shThetaProd (a b c d : ℝ) (τ : ℍ) : ℂ :=
  shThetaDeriv a b τ * shTheta c d τ

/-- Affine Igusa action of `M ∈ SL(2, ℤ)` on characteristics `(a, b) ∈ ℝ²`. -/
noncomputable def igusaAct (M : SL(2, ℤ)) (a b : ℝ) : ℝ × ℝ :=
  ((M 0 0 : ℝ) * a + (M 1 0 : ℝ) * b + (M 0 0 : ℝ) * (M 1 0 : ℝ) / 2,
   (M 0 1 : ℝ) * a + (M 1 1 : ℝ) * b + (M 0 1 : ℝ) * (M 1 1 : ℝ) / 2)

/-- Quadratic Igusa phase (in units of `π i`) for a single theta factor. -/
noncomputable def igusaPsi (M : SL(2, ℤ)) (a b : ℝ) : ℝ :=
  -((M 0 0 : ℝ) * (M 0 1 : ℝ) * a ^ 2 + (M 1 0 : ℝ) * (M 1 1 : ℝ) * b ^ 2 +
    2 * (M 0 1 : ℝ) * (M 1 0 : ℝ) * a * b +
    (M 0 1 : ℝ) * (M 1 1 : ℝ) * ((M 0 0 : ℝ) * a + (M 1 0 : ℝ) * b))

/-- Exact `ZMod 4`-valued multiplier exponent `chi4` (giving `I ^ (chi4 M).val`). -/
def chi4 (p q r _s : ZMod 4) : ZMod 4 :=
  if p.val % 2 = 0 then -r
  else if r.val % 2 = 0 then p - 1
  else (p - 1) * (1 - q) + q

def chi4SL (M : SL(2, ℤ)) : ZMod 4 :=
  chi4 (M 0 0 : ZMod 4) (M 0 1 : ZMod 4) (M 1 0 : ZMod 4) (M 1 1 : ZMod 4)

lemma chi4_mul_T (p q r s : ZMod 4) (hdet : p * s - q * r = 1) :
    chi4 p (p + q) r (r + s) = chi4 p q r s + ((p.val * r.val % 2 : ℕ) : ZMod 4) := by
  revert p q r s hdet; decide

lemma chi4_mul_S (p q r s : ZMod 4) (hdet : p * s - q * r = 1) :
    chi4 q (-p) s (-r) = chi4 p q r s + 3 := by
  revert p q r s hdet; decide

lemma chi4_one : chi4SL 1 = 0 := by
  simp [chi4SL, chi4]

lemma chi4_T : chi4SL ModularGroup.T = 0 := by
  simp [chi4SL, ModularGroup.T, chi4]

lemma chi4_S : chi4SL ModularGroup.S = 3 := by
  simp only [chi4SL, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
    Int.cast_neg]
  decide

private lemma I_pow_three : (I : ℂ) ^ 3 = -I := by
  rw [pow_succ, I_sq]; ring

private lemma I_pow_four : (I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, I_sq]; ring

private lemma I_pow_zmod4_add (x y : ZMod 4) :
    I ^ (x + y).val = I ^ x.val * I ^ y.val := by
  rw [ZMod.val_add, ← pow_add]
  have hdiv : (x.val + y.val) = 4 * ((x.val + y.val) / 4) + (x.val + y.val) % 4 :=
    (Nat.div_add_mod _ 4).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, I_pow_four, one_pow, one_mul]

private lemma denom_T_eq (τ : ℍ) : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
  change (((0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((1 : ℤ) : ℝ) : ℂ) = 1
  norm_num

private lemma denom_S_eq (τ : ℍ) : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
  change (((1 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((0 : ℤ) : ℝ) : ℂ) = (τ : ℂ)
  norm_num

lemma shThetaProd_slash_T (a b c d : ℝ) :
    (shThetaProd a b c d) ∣[(2 : ℤ)] ModularGroup.T =
      fun τ => cexp (π * I * (igusaPsi ModularGroup.T a b + igusaPsi ModularGroup.T c d)) *
        shThetaProd (igusaAct ModularGroup.T a b).1 (igusaAct ModularGroup.T a b).2
          (igusaAct ModularGroup.T c d).1 (igusaAct ModularGroup.T c d).2 τ := by
  ext τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul, denom_T_eq]
  have hact (x y : ℝ) : igusaAct ModularGroup.T x y = (x, y + x + 1 / 2) := by
    simp only [igusaAct, ModularGroup.T, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one]
    ext <;> ring
  have hpsi (x y : ℝ) : igusaPsi ModularGroup.T x y = -(x ^ 2 + x) := by
    simp only [igusaPsi, ModularGroup.T, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one]
    ring
  rw [hact a b, hact c d, hpsi a b, hpsi c d]
  simp only [shThetaProd, UpperHalfPlane.coe_vadd, one_zpow, mul_one]
  rw [show ((1 : ℝ) : ℂ) + (τ : ℂ) = (τ : ℂ) + 1 by simp [add_comm],
    shThetaDeriv_add_one a b τ.2, shTheta_add_one c d τ.2]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

lemma shThetaProd_slash_S (a b c d : ℝ) :
    (shThetaProd a b c d) ∣[(2 : ℤ)] ModularGroup.S =
      fun τ => (-I) * cexp (π * I * (igusaPsi ModularGroup.S a b + igusaPsi ModularGroup.S c d)) *
        shThetaProd (igusaAct ModularGroup.S a b).1 (igusaAct ModularGroup.S a b).2
          (igusaAct ModularGroup.S c d).1 (igusaAct ModularGroup.S c d).2 τ := by
  ext τ
  have hτne : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_S_smul, denom_S_eq]
  have hact (x y : ℝ) : igusaAct ModularGroup.S x y = (y, -x) := by
    simp only [igusaAct, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg]
    ext <;> ring
  have hpsi (x y : ℝ) : igusaPsi ModularGroup.S x y = 2 * x * y := by
    simp only [igusaPsi, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      Int.cast_neg]
    ring
  rw [hact a b, hact c d, hpsi a b, hpsi c d]
  simp only [shThetaProd]
  change shThetaDeriv a b (-(τ : ℂ))⁻¹ * shTheta c d (-(τ : ℂ))⁻¹ * (τ : ℂ) ^ (-2 : ℤ) = _
  rw [show (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) by rw [inv_neg]; ring,
    shThetaDeriv_S a b τ.2, shTheta_S c d τ.2]
  have hsq : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = -I * (τ : ℂ) := by
    have hne : -I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτne
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  have hzpow : ((τ : ℂ) ^ (-2 : ℤ)) = ((τ : ℂ) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [hzpow]
  have hexp : cexp (2 * π * I * ↑a * ↑b) * cexp (2 * π * I * ↑c * ↑d) =
      cexp (π * I * (↑(2 * a * b) + ↑(2 * c * d))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (τ : ℂ) * (-I * ↑τ) ^ (1 / 2 : ℂ) * cexp (2 * π * I * ↑a * ↑b) * shThetaDeriv b (-a) ↑τ *
        ((-I * ↑τ) ^ (1 / 2 : ℂ) * cexp (2 * π * I * ↑c * ↑d) * shTheta d (-c) ↑τ) *
        ((τ : ℂ) ^ 2)⁻¹
      = ((τ : ℂ) * ((-I * ↑τ) ^ (1 / 2 : ℂ) * (-I * ↑τ) ^ (1 / 2 : ℂ)) * ((τ : ℂ) ^ 2)⁻¹) *
        (cexp (2 * π * I * ↑a * ↑b) * cexp (2 * π * I * ↑c * ↑d)) *
        (shThetaDeriv b (-a) ↑τ * shTheta d (-c) ↑τ) := by ring
    _ = ((τ : ℂ) * (-I * ↑τ) * ((τ : ℂ) ^ 2)⁻¹) *
        (cexp (2 * π * I * ↑a * ↑b) * cexp (2 * π * I * ↑c * ↑d)) *
        (shThetaDeriv b (-a) ↑τ * shTheta d (-c) ↑τ) := by rw [hsq]
    _ = (-I) * (cexp (2 * π * I * ↑a * ↑b) * cexp (2 * π * I * ↑c * ↑d)) *
        (shThetaDeriv b (-a) ↑τ * shTheta d (-c) ↑τ) := by
          congr 2; field_simp [hτne]
    _ = _ := by rw [hexp]

/-- The universal Igusa transformation formula for `shThetaProd` under `M : SL(2, ℤ)`. -/
def IgusaHolds (M : SL(2, ℤ)) : Prop :=
  ∀ a b c d : ℝ,
    (shThetaProd a b c d) ∣[(2 : ℤ)] M =
      fun τ => (I ^ (chi4SL M).val) *
        cexp (π * I * (igusaPsi M a b + igusaPsi M c d)) *
        shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
          (igusaAct M c d).1 (igusaAct M c d).2 τ

lemma igusaHolds_one : IgusaHolds 1 := by
  intro a b c d
  ext τ
  simp [SlashAction.slash_one, chi4_one, igusaPsi, igusaAct]

private lemma igusaAct_mul_T_eq (M : SL(2, ℤ)) (a b : ℝ) :
    let a1 := (igusaAct M a b).1
    let b1 := (igusaAct M a b).2
    let q : ℤ := M 0 1; let r : ℤ := M 1 0
    (igusaAct ModularGroup.T a1 b1).1 = (igusaAct (M * ModularGroup.T) a b).1 ∧
    (igusaAct ModularGroup.T a1 b1).2 = (igusaAct (M * ModularGroup.T) a b).2 + ((-q * r : ℤ) : ℝ) := by
  have hdet : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = 1 := by
    have := M.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  constructor
  · simp only [igusaAct, Matrix.SpecialLinearGroup.coe_mul]
    simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [igusaAct, Matrix.SpecialLinearGroup.coe_mul]
    simp only [ModularGroup.T, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    push_cast
    linear_combination -(1 / 2 : ℝ) * hdet

private lemma igusaAct_mul_S_eq (M : SL(2, ℤ)) (a b : ℝ) :
    let a1 := (igusaAct M a b).1
    let b1 := (igusaAct M a b).2
    let p : ℤ := M 0 0; let r : ℤ := M 1 0
    (igusaAct ModularGroup.S a1 b1).1 = (igusaAct (M * ModularGroup.S) a b).1 ∧
    (igusaAct ModularGroup.S a1 b1).2 = (igusaAct (M * ModularGroup.S) a b).2 + ((-p * r : ℤ) : ℝ) := by
  constructor
  · simp only [igusaAct, Matrix.SpecialLinearGroup.coe_mul]
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [igusaAct, Matrix.SpecialLinearGroup.coe_mul]
    simp only [ModularGroup.S, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, mul_neg, add_zero]
    push_cast
    ring

private lemma igusaPsi_mul_T (M : SL(2, ℤ)) (a b : ℝ) :
    let a1 := (igusaAct M a b).1
    let b1 := (igusaAct M a b).2
    let p : ℤ := M 0 0; let q : ℤ := M 0 1; let r : ℤ := M 1 0
    igusaPsi M a b + igusaPsi ModularGroup.T a1 b1 +
      2 * (igusaAct (M * ModularGroup.T) a b).1 * ((-q * r : ℤ) : ℝ) -
      igusaPsi (M * ModularGroup.T) a b =
      -((p : ℝ) * r) ^ 2 / 4 - (p : ℝ) * r / 2 - (p : ℝ) * q * r ^ 2 := by
  have hdet : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = 1 := by
    have := M.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  simp only [igusaPsi, igusaAct, Matrix.SpecialLinearGroup.coe_mul]
  simp only [ModularGroup.T,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  push_cast
  linear_combination ((M 0 0 : ℝ) * a + (M 1 0 : ℝ) * b) * hdet

private lemma igusaPsi_mul_S (M : SL(2, ℤ)) (a b : ℝ) :
    let a1 := (igusaAct M a b).1
    let b1 := (igusaAct M a b).2
    let p : ℤ := M 0 0; let q : ℤ := M 0 1; let r : ℤ := M 1 0; let s : ℤ := M 1 1
    igusaPsi M a b + igusaPsi ModularGroup.S a1 b1 +
      2 * (igusaAct (M * ModularGroup.S) a b).1 * ((-p * r : ℤ) : ℝ) -
      igusaPsi (M * ModularGroup.S) a b =
      -((p : ℝ) * q * r * s) / 2 := by
  simp only [igusaPsi, igusaAct, Matrix.SpecialLinearGroup.coe_mul]
  simp only [ModularGroup.S,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    mul_neg, add_zero, zero_add]
  push_cast
  ring

private lemma zmod4_val_mod_two (x : ℤ) : (x : ZMod 4).val % 2 = x.natAbs % 2 := by
  have h1 : ((x : ZMod 4).val : ℤ) = x % 4 := by
    simpa using ZMod.val_intCast (n := 4) x
  omega

private lemma cexp_cocycle_T (p q r : ℤ) :
    cexp (π * I * (2 * (-((p : ℂ) * r) ^ 2 / 4 - (p : ℂ) * r / 2 - (p : ℂ) * q * r ^ 2))) =
      I ^ ((((p : ZMod 4).val * (r : ZMod 4).val % 2 : ℕ) : ZMod 4)).val := by
  have hparity : (((p : ZMod 4).val * (r : ZMod 4).val % 2 : ℕ) : ZMod 4).val =
      if Even (p * r) then 0 else 1 := by
    have hprod : (p : ZMod 4).val * (r : ZMod 4).val % 2 = (p * r).natAbs % 2 := by
      rw [Nat.mul_mod, zmod4_val_mod_two, zmod4_val_mod_two, ← Nat.mul_mod, Int.natAbs_mul]
    rw [hprod]
    rcases Int.even_or_odd (p * r) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h0 : (p * r).natAbs % 2 = 0 := by omega
      simp [h0, show Even (p * r) from ⟨k, hk⟩]
    · have h1 : (p * r).natAbs % 2 = 1 := by omega
      have hne : ¬ Even (p * r) := by rintro ⟨m, hm⟩; omega
      simp only [h1, hne, ↓reduceIte, Nat.cast_one]
      rfl
  rw [hparity]
  rcases Int.even_or_odd (p * r) with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [show Even (p * r) from ⟨k, hk⟩, ↓reduceIte, pow_zero]
    have hkc : (p : ℂ) * r = 2 * (k : ℂ) := by exact_mod_cast (show p * r = 2 * k by omega)
    have hexp : π * I * (2 * (-((p : ℂ) * r) ^ 2 / 4 - (p : ℂ) * r / 2 - (p : ℂ) * q * r ^ 2)) =
        2 * π * I * ((-k ^ 2 - k - p * q * r ^ 2 : ℤ) : ℂ) := by
      push_cast; rw [hkc]; ring
    rw [hexp, cexp_two_pi_I_int]
  · have hne : ¬ Even (p * r) := by rintro ⟨m, hm⟩; omega
    simp only [hne, ↓reduceIte, pow_one]
    have hkc : (p : ℂ) * r = 2 * (k : ℂ) + 1 := by exact_mod_cast hk
    have hexp : π * I * (2 * (-((p : ℂ) * r) ^ 2 / 4 - (p : ℂ) * r / 2 - (p : ℂ) * q * r ^ 2)) =
        (π / 2 : ℂ) * I + 2 * π * I * ((-k ^ 2 - 2 * k - 1 - p * q * r ^ 2 : ℤ) : ℂ) := by
      push_cast; rw [hkc]; ring
    rw [hexp, Complex.exp_add, cexp_two_pi_I_int, mul_one, Complex.exp_pi_div_two_mul_I]

private lemma cexp_cocycle_S (M : SL(2, ℤ)) :
    cexp (π * I * (2 * (-((M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) * (M 1 1 : ℂ)) / 2))) = 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := M.2; rwa [Matrix.det_fin_two] at this
  have heven : Even (M 0 0 * M 0 1 * M 1 0 * M 1 1) := by
    have : M 0 0 * M 0 1 * M 1 0 * M 1 1 = (M 0 0 * M 1 1) * (M 0 1 * M 1 0) := by ring
    rw [this]
    rcases Int.even_or_odd (M 0 1 * M 1 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(M 0 0 * M 1 1) * k, by rw [hk]; ring⟩
    · have h1 : M 0 0 * M 1 1 = 2 * (k + 1) := by omega
      exact ⟨(k + 1) * (M 0 1 * M 1 0), by rw [h1]; ring⟩
  obtain ⟨k, hk⟩ := heven
  have hkc : (M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) * (M 1 1 : ℂ) = 2 * (k : ℂ) := by
    exact_mod_cast (show M 0 0 * M 0 1 * M 1 0 * M 1 1 = 2 * k by omega)
  have hexp : π * I * (2 * (-((M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) * (M 1 1 : ℂ)) / 2)) =
      2 * π * I * ((-k : ℤ) : ℂ) := by
    push_cast; rw [hkc]; ring
  rw [hexp, cexp_two_pi_I_int]

private lemma SL_det_zmod4 (M : SL(2, ℤ)) :
    (M 0 0 : ZMod 4) * (M 1 1 : ZMod 4) - (M 0 1 : ZMod 4) * (M 1 0 : ZMod 4) = 1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := M.2; rwa [Matrix.det_fin_two] at this
  have h' := congrArg (Int.cast : ℤ → ZMod 4) h
  simpa using h'

lemma igusaHolds_mul_T {M : SL(2, ℤ)} (hM : IgusaHolds M) :
    IgusaHolds (M * ModularGroup.T) := by
  intro a b c d
  have hmul : (shThetaProd a b c d) ∣[(2 : ℤ)] (M * ModularGroup.T) =
      ((shThetaProd a b c d) ∣[(2 : ℤ)] M) ∣[(2 : ℤ)] ModularGroup.T := by
    rw [SlashAction.slash_mul]
  rw [hmul, hM a b c d]
  have hsmul : (fun τ => (I ^ (chi4SL M).val *
        cexp (π * I * (igusaPsi M a b + igusaPsi M c d))) *
        shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
          (igusaAct M c d).1 (igusaAct M c d).2 τ) ∣[(2 : ℤ)] ModularGroup.T =
      fun τ => (I ^ (chi4SL M).val * cexp (π * I * (igusaPsi M a b + igusaPsi M c d))) *
        ((shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
          (igusaAct M c d).1 (igusaAct M c d).2) ∣[(2 : ℤ)] ModularGroup.T) τ := by
    ext τ; simp [ModularForm.SL_slash_apply, mul_assoc]
  rw [hsmul, shThetaProd_slash_T]
  ext τ
  dsimp only
  have hchi : chi4SL (M * ModularGroup.T) =
      chi4SL M + ((((M 0 0 : ZMod 4).val * (M 1 0 : ZMod 4).val % 2 : ℕ) : ZMod 4)) := by
    unfold chi4SL
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    simp only [ModularGroup.T, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, Int.cast_add]
    exact chi4_mul_T _ _ _ _ (SL_det_zmod4 M)
  rw [hchi, I_pow_zmod4_add, ← cexp_cocycle_T (M 0 0) (M 0 1) (M 1 0)]
  obtain ⟨ha1, ha2⟩ := igusaAct_mul_T_eq M a b
  obtain ⟨hc1, hc2⟩ := igusaAct_mul_T_eq M c d
  unfold shThetaProd
  rw [ha1, ha2, hc1, hc2]
  have hshift1 := shThetaDeriv_add_int (igusaAct (M * ModularGroup.T) a b).1
    (igusaAct (M * ModularGroup.T) a b).2 0 (-(M 0 1) * (M 1 0)) τ.2
  have hshift2 := shTheta_add_int (igusaAct (M * ModularGroup.T) c d).1
    (igusaAct (M * ModularGroup.T) c d).2 0 (-(M 0 1) * (M 1 0)) τ.2
  simp only [Int.cast_zero, add_zero] at hshift1 hshift2
  rw [hshift1, hshift2]
  have hpsi1 := igusaPsi_mul_T M a b
  have hpsi2 := igusaPsi_mul_T M c d
  have hexp_all :
      cexp (π * I * ((igusaPsi M a b : ℂ) + igusaPsi M c d)) *
        (cexp (π * I * ((igusaPsi ModularGroup.T (igusaAct M a b).1 (igusaAct M a b).2 : ℂ) +
          igusaPsi ModularGroup.T (igusaAct M c d).1 (igusaAct M c d).2)) *
        (cexp (2 * π * I * ↑(igusaAct (M * ModularGroup.T) a b).1 * ↑(-(M 0 1) * M 1 0)) *
        cexp (2 * π * I * ↑(igusaAct (M * ModularGroup.T) c d).1 * ↑(-(M 0 1) * M 1 0)))) =
      cexp (π * I * (2 * (-((M 0 0 : ℂ) * (M 1 0 : ℂ)) ^ 2 / 4 - (M 0 0 : ℂ) * (M 1 0 : ℂ) / 2 -
          (M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) ^ 2))) *
        cexp (π * I * ((igusaPsi (M * ModularGroup.T) a b : ℂ) + igusaPsi (M * ModularGroup.T) c d)) := by
    simp only [← Complex.exp_add]
    apply congrArg Complex.exp
    have h1c : (igusaPsi M a b : ℂ) + igusaPsi ModularGroup.T (igusaAct M a b).1 (igusaAct M a b).2 +
        2 * (igusaAct (M * ModularGroup.T) a b).1 * ↑(-(M 0 1) * M 1 0) -
        igusaPsi (M * ModularGroup.T) a b =
        -((M 0 0 : ℂ) * (M 1 0 : ℂ)) ^ 2 / 4 - (M 0 0 : ℂ) * (M 1 0 : ℂ) / 2 -
        (M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) ^ 2 := by exact_mod_cast hpsi1
    have h2c : (igusaPsi M c d : ℂ) + igusaPsi ModularGroup.T (igusaAct M c d).1 (igusaAct M c d).2 +
        2 * (igusaAct (M * ModularGroup.T) c d).1 * ↑(-(M 0 1) * M 1 0) -
        igusaPsi (M * ModularGroup.T) c d =
        -((M 0 0 : ℂ) * (M 1 0 : ℂ)) ^ 2 / 4 - (M 0 0 : ℂ) * (M 1 0 : ℂ) / 2 -
        (M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) ^ 2 := by exact_mod_cast hpsi2
    push_cast at h1c h2c ⊢
    linear_combination π * I * h1c + π * I * h2c
  have hT_alg : ∀ (u v w1 w2 w3 w4 x y z : ℂ),
      w1 * (w2 * (w3 * w4)) = v * z →
      u * w1 * (w2 * (w3 * x * (w4 * y))) = u * v * z * (x * y) := by
    intro u v w1 w2 w3 w4 x y z h
    calc u * w1 * (w2 * (w3 * x * (w4 * y)))
        = u * (w1 * (w2 * (w3 * w4))) * (x * y) := by ring
      _ = u * (v * z) * (x * y) := by rw [h]
      _ = u * v * z * (x * y) := by ring
  exact hT_alg _ _ _ _ _ _ _ _ _ hexp_all

lemma igusaHolds_mul_S {M : SL(2, ℤ)} (hM : IgusaHolds M) :
    IgusaHolds (M * ModularGroup.S) := by
  intro a b c d
  have hmul : (shThetaProd a b c d) ∣[(2 : ℤ)] (M * ModularGroup.S) =
      ((shThetaProd a b c d) ∣[(2 : ℤ)] M) ∣[(2 : ℤ)] ModularGroup.S := by
    rw [SlashAction.slash_mul]
  rw [hmul, hM a b c d]
  have hsmul : (fun τ => (I ^ (chi4SL M).val *
        cexp (π * I * (igusaPsi M a b + igusaPsi M c d))) *
        shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
          (igusaAct M c d).1 (igusaAct M c d).2 τ) ∣[(2 : ℤ)] ModularGroup.S =
      fun τ => (I ^ (chi4SL M).val * cexp (π * I * (igusaPsi M a b + igusaPsi M c d))) *
        ((shThetaProd (igusaAct M a b).1 (igusaAct M a b).2
          (igusaAct M c d).1 (igusaAct M c d).2) ∣[(2 : ℤ)] ModularGroup.S) τ := by
    ext τ; simp [ModularForm.SL_slash_apply, mul_assoc]
  rw [hsmul, shThetaProd_slash_S]
  ext τ
  dsimp only
  have hchi : chi4SL (M * ModularGroup.S) = chi4SL M + 3 := by
    unfold chi4SL
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    simp only [ModularGroup.S, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, mul_neg, add_zero, zero_add,
      Int.cast_neg]
    exact chi4_mul_S _ _ _ _ (SL_det_zmod4 M)
  rw [hchi, I_pow_zmod4_add]
  have hI3 : I ^ (3 : ZMod 4).val = -I := by
    change I ^ 3 = -I; exact I_pow_three
  rw [hI3]
  obtain ⟨ha1, ha2⟩ := igusaAct_mul_S_eq M a b
  obtain ⟨hc1, hc2⟩ := igusaAct_mul_S_eq M c d
  unfold shThetaProd
  rw [ha1, ha2, hc1, hc2]
  have hshift1 := shThetaDeriv_add_int (igusaAct (M * ModularGroup.S) a b).1
    (igusaAct (M * ModularGroup.S) a b).2 0 (-(M 0 0) * (M 1 0)) τ.2
  have hshift2 := shTheta_add_int (igusaAct (M * ModularGroup.S) c d).1
    (igusaAct (M * ModularGroup.S) c d).2 0 (-(M 0 0) * (M 1 0)) τ.2
  simp only [Int.cast_zero, add_zero] at hshift1 hshift2
  rw [hshift1, hshift2]
  have hpsi1 := igusaPsi_mul_S M a b
  have hpsi2 := igusaPsi_mul_S M c d
  have hexp_all :
      cexp (π * I * ((igusaPsi M a b : ℂ) + igusaPsi M c d)) *
        (cexp (π * I * ((igusaPsi ModularGroup.S (igusaAct M a b).1 (igusaAct M a b).2 : ℂ) +
          igusaPsi ModularGroup.S (igusaAct M c d).1 (igusaAct M c d).2)) *
        (cexp (2 * π * I * ↑(igusaAct (M * ModularGroup.S) a b).1 * ↑(-(M 0 0) * M 1 0)) *
        cexp (2 * π * I * ↑(igusaAct (M * ModularGroup.S) c d).1 * ↑(-(M 0 0) * M 1 0)))) =
      cexp (π * I * ((igusaPsi (M * ModularGroup.S) a b : ℂ) + igusaPsi (M * ModularGroup.S) c d)) := by
    rw [← one_mul (cexp (π * I * ((igusaPsi (M * ModularGroup.S) a b : ℂ) + _))), ← cexp_cocycle_S M]
    simp only [← Complex.exp_add]
    apply congrArg Complex.exp
    have h1c : (igusaPsi M a b : ℂ) + igusaPsi ModularGroup.S (igusaAct M a b).1 (igusaAct M a b).2 +
        2 * (igusaAct (M * ModularGroup.S) a b).1 * ↑(-(M 0 0) * M 1 0) -
        igusaPsi (M * ModularGroup.S) a b =
        -((M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) * (M 1 1 : ℂ)) / 2 := by exact_mod_cast hpsi1
    have h2c : (igusaPsi M c d : ℂ) + igusaPsi ModularGroup.S (igusaAct M c d).1 (igusaAct M c d).2 +
        2 * (igusaAct (M * ModularGroup.S) c d).1 * ↑(-(M 0 0) * M 1 0) -
        igusaPsi (M * ModularGroup.S) c d =
        -((M 0 0 : ℂ) * (M 0 1 : ℂ) * (M 1 0 : ℂ) * (M 1 1 : ℂ)) / 2 := by exact_mod_cast hpsi2
    push_cast at h1c h2c ⊢
    linear_combination π * I * h1c + π * I * h2c
  have hS_alg : ∀ (u v w1 w2 w3 w4 x y z : ℂ),
      w1 * (w2 * (w3 * w4)) = z →
      u * w1 * (v * w2 * (w3 * x * (w4 * y))) = u * v * z * (x * y) := by
    intro u v w1 w2 w3 w4 x y z h
    calc u * w1 * (v * w2 * (w3 * x * (w4 * y)))
        = u * v * (w1 * (w2 * (w3 * w4))) * (x * y) := by ring
      _ = u * v * z * (x * y) := by rw [h]
  exact hS_alg _ _ _ _ _ _ _ _ _ hexp_all

lemma igusaHolds_mul_S_inv {M : SL(2, ℤ)} (hM : IgusaHolds M) :
    IgusaHolds (M * ModularGroup.S⁻¹) := by
  have hS4 : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hS4, ← mul_assoc, ← mul_assoc]
  exact igusaHolds_mul_S (igusaHolds_mul_S (igusaHolds_mul_S hM))

lemma igusaHolds_mul_T_inv {M : SL(2, ℤ)} (hM : IgusaHolds M) :
    IgusaHolds (M * ModularGroup.T⁻¹) := by
  have hTinv : ModularGroup.T⁻¹ =
      ModularGroup.S * ModularGroup.S * ModularGroup.S *
      ModularGroup.T * ModularGroup.S * ModularGroup.T * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hTinv]
  simp only [← mul_assoc]
  exact igusaHolds_mul_S (igusaHolds_mul_T (igusaHolds_mul_S (igusaHolds_mul_T
    (igusaHolds_mul_S (igusaHolds_mul_S (igusaHolds_mul_S hM))))))

/-- Universal Igusa transformation law for `shThetaProd` on ALL of `SL(2, ℤ)`. -/
theorem igusaHolds_all (M : SL(2, ℤ)) : IgusaHolds M := by
  have hmem : M ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  refine Subgroup.closure_induction_right (p := fun g _ => IgusaHolds g) igusaHolds_one ?_ ?_ hmem
  · intro g _ x hx hg
    rcases hx with rfl | rfl
    · exact igusaHolds_mul_S hg
    · exact igusaHolds_mul_T hg
  · intro g _ x hx hg
    rcases hx with rfl | rfl
    · exact igusaHolds_mul_S_inv hg
    · exact igusaHolds_mul_T_inv hg

end Conjectures.MathEncyclopedia.TunnellConverseOdd
