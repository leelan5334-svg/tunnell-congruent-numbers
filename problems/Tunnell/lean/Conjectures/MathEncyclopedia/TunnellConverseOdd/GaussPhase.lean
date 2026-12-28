import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussReciprocity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Evaluation of the unweighted quadratic exponential sum for odd m.
The two cases mod 4 distinguish a positive real value from a positive
imaginary value.
-/

open Complex Real Filter Topology
namespace Phase

variable (m : ℕ) [NeZero m]

lemma principal_root :
    (-I * (2/(m:ℂ))) ^ (1/2:ℂ) = (1-I) / (Real.sqrt m:ℂ) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : ‖-I * (2/(m:ℂ))‖ = 2 / (m:ℝ) := by simp
  have hi : (-I * (2/(m:ℂ))).im < 0 := by
    rw [← ofReal_natCast,← ofReal_ofNat,← ofReal_div,im_mul_ofReal]
    simp only [neg_im,I_im,neg_mul,one_mul,neg_lt_zero]
    exact div_pos (by norm_num) hm
  have hr : (-I * (2/(m:ℂ))).re = 0 := by
    rw [← ofReal_natCast,← ofReal_ofNat,← ofReal_div,re_mul_ofReal]
    simp
  have hh : Real.sqrt (2 / (m:ℝ) / 2) = 1 / Real.sqrt m := by
    rw [show 2 / (m:ℝ) / 2 = 1/m by ring,one_div,Real.sqrt_inv,one_div]
  rw [one_div]
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re,hr,hn,add_zero,hh,div_ofReal_re]
    simp
  · rw [Complex.cpow_inv_two_im_eq_neg_sqrt hi,hr,hn,sub_zero,hh,div_ofReal_im]
    simp [neg_div]

omit [NeZero m] in
lemma two_phase : finitePhase (-(m:ℤ)) 2 = 1 + (-I)^m := by
  rw [finitePhase,Fin.sum_univ_two]
  norm_num [term]
  rw [show -((π:ℂ)*I*(m:ℂ))/2 = (m:ℂ) * (-π/2*I) by ring,Complex.exp_nat_mul,
    Complex.exp_neg_pi_div_two_mul_I]

omit [NeZero m] in
lemma neg_I_pow (ho : Odd m) : (-I)^m = if m % 4 = 1 then -I else I := by
  have h4 : (-I)^4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul]; simp
  have hh : (-I)^m = (-I)^(m % 4) := by
    conv_lhs => rw [← Nat.mod_add_div m 4,pow_add,pow_mul,h4,one_pow,mul_one]
  have h := Nat.odd_iff.mp ho
  rw [hh]
  rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with hm|hm
  · rw [hm,ite_eq_left rfl,pow_one]
  · rw [hm,ite_eq_right (by decide),pow_succ]
    simp

theorem evaluate_odd (ho : Odd m) :
    finitePhase 2 m = (if m % 4 = 1 then 1 else I) * (Real.sqrt m:ℂ) := by
  have H := finite_reciprocity m
  rw [principal_root,two_phase,neg_I_pow m ho] at H
  have hn : (Real.sqrt m:ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))).ne'
  have hi : (1-I) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  apply mul_left_cancel₀ (div_ne_zero hi hn)
  rw [H]
  split_ifs
  · field_simp
    ring
  · field_simp
    linear_combination I_sq

lemma finite_eq_zmod :
    finitePhase 2 m = ∑ x : ZMod m, ZMod.stdAddChar (x^2) := by
  unfold finitePhase
  refine Finset.sum_nbij' (fun j : Fin m => (j.val : ZMod m))
    (fun x : ZMod m => (⟨x.val,x.val_lt⟩ : Fin m)) (by simp) (by simp) ?_ ?_ ?_
  · intro j _
    exact Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  · intro x _
    exact ZMod.natCast_zmod_val _
  · intro j _
    rw [show (j.val:ZMod m)^2 = (((j.val:ℤ)^2:ℤ):ZMod m) by push_cast; rfl,
      ZMod.stdAddChar_coe,term]
    push_cast
    ring_nf

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
