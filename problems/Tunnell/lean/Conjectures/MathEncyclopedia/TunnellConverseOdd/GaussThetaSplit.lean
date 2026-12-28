import Conjectures.MathEncyclopedia.TunnellConverseOdd.ThetaModularity
import Mathlib.Logic.Equiv.Fin.Basic

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A finite Fourier dissection of the theta series near a rational cusp.
The parity hypothesis makes the phase periodic on residue classes.
The square root is always the principal complex power.
-/

open Complex Real Filter Topology
namespace Phase

noncomputable def term (a : ℤ) (m : ℕ) (j : Fin m) : ℂ :=
  cexp (π * I * a * (j.val:ℂ)^2 / m)

noncomputable def pole (a : ℤ) (m : ℕ) (v : ℂ) : ℂ :=
  (a:ℂ) / m + (-1/v)/(m:ℂ)^2

noncomputable def packet (a : ℤ) (m : ℕ) (v : ℂ) : ℂ :=
  ∑ j : Fin m, term a m j * shTheta 0 (-(j.val / (m:ℝ))) v

noncomputable def finitePhase (a : ℤ) (m : ℕ) := ∑ j : Fin m, term a m j

variable {a : ℤ} {m : ℕ} [NeZero m] {v : ℂ}

lemma neg_inv_im (hv : 0 < v.im) : 0 < (-1/v).im := by
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  rw [neg_div,one_div,neg_im,inv_im,neg_div,neg_neg]
  exact div_pos hv (normSq_pos.mpr hn)

lemma pole_im (a : ℤ) (m : ℕ) [NeZero m] (hv : 0 < v.im) : 0 < (pole a m v).im := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h := neg_inv_im hv
  rw [pole,← ofReal_natCast,← ofReal_pow,← ofReal_intCast,← ofReal_div,
    Complex.add_im,ofReal_im,zero_add,div_ofReal_im]
  exact div_pos h (by positivity)

set_option maxHeartbeats 500000 in
lemma split_term (he : Even (a*(m:ℤ))) (j : Fin m) (r : ℤ) (v : ℂ) :
    shThetaTerm 0 0 (pole a m v) (r*m+j.val) =
      term a m j * shThetaTerm (j.val/(m:ℝ)) 0 (-1/v) r := by
  obtain ⟨h,hh⟩ := he
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc : (a:ℂ)*m = h+h := by exact_mod_cast hh
  have hx := Complex.exp_int_mul_two_pi_mul_I (h*r^2+a*r*j.val)
  rw [shThetaTerm,term,shThetaTerm,pole,← Complex.exp_add]
  conv_rhs =>
    rw [← mul_one (cexp _)]
    rhs
    rw [← hx]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [mul_zero,add_zero]
  rw [show (h:ℂ) = (a:ℂ)*m/2 by linear_combination -hc/2]
  field_simp [hm]
  ring

lemma split (he : Even (a*(m:ℤ))) (hv : 0 < v.im) :
    shTheta 0 0 (pole a m v) = (-I * v) ^ (1/2:ℂ) * packet a m v := by
  let e : Fin m × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv m).symm
  have hsum := e.hasSum_iff.mpr (hasSum_shThetaTerm 0 0 (pole_im a m hv))
  rw [packet,Finset.mul_sum]
  refine HasSum.unique (hsum.prod_fiberwise ?_) (hasSum_fintype _)
  intro j
  have hz := (hasSum_shThetaTerm (j.val/(m:ℝ)) 0 (neg_inv_im hv)).mul_left (term a m j)
  rw [shTheta_S _ _ hv,ofReal_zero,mul_zero,Complex.exp_zero,mul_one,mul_left_comm] at hz
  exact hz.congr_fun fun r => split_term he j r v

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
