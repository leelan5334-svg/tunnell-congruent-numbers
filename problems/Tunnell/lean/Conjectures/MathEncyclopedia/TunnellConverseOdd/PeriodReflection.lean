import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspCentral

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Two symmetries of the CM primitive fix the boundary terms of the
level 32 symbol. Here the half-period is obtained from the Fourier
support. A single Farey edge then relates the symbols at 1/3 and 1/8.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

lemma fCM_half (τ : ℍ) :
    fCM (ofComplex ((τ:ℂ)+((1/2:ℚ):ℂ))) = -fCM τ := by
  have ht : 0 < ((τ:ℂ)+((1/2:ℚ):ℂ)).im := by simpa using τ.im_pos
  have hq : Function.Periodic.qParam 1 (ofComplex ((τ:ℂ)+((1/2:ℚ):ℂ))) =
      -Function.Periodic.qParam 1 (τ:ℂ) := by
    rw [ofComplex_apply_of_im_pos ht]
    simp only [Function.Periodic.qParam,ofReal_one,div_one,Rat.cast_div,
      Rat.cast_one,Rat.cast_ofNat]
    rw [show 2*(π:ℂ)*I*((τ:ℂ)+1/2) = π*I+2*π*I*(τ:ℂ) by ring,
      Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
  refine (hasSum_fCM_qExpansion _).unique ((hasSum_fCM_qExpansion τ).neg.congr_fun ?_)
  intro m
  rw [hq]
  by_cases hm : m % 4 = 1
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_pow,smul_neg]
  · simp [cmCoeff_eq_zero_of_mod_four_ne_one hm]

variable {P : ℂ → ℂ} (hP : CuspPrimitive fCM P)
include hP

lemma CuspPrimitive.half (τ : ℍ) :
    P ((τ:ℂ)+((1/2:ℚ):ℂ)) = -P τ := by
  have hd (z : ℍ) :
      HasDerivAt (fun w : ℂ => P (w+((1/2:ℚ):ℂ))) (-fCM z) (z:ℂ) := by
    rw [← fCM_half z]
    exact hP.shift_deriv z z.im_pos _
  obtain ⟨C,hC⟩ := primitive_constant hd (fun z => (hP.deriv z).neg)
  have ht := (hP.vanish.comp (vertical_infty (1/2))).sub (hP.vanish.comp (vertical_infty 0)).neg
  have hc : C = 0 - -(0:ℂ) := by
    refine tendsto_nhds_unique ?_ ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    simp only [Function.comp_apply,vertical_coe _ ht',Rat.cast_zero,zero_add]
    have h := hC (vertical 0 t)
    simp only [Pi.neg_apply,vertical_coe _ ht',Rat.cast_zero,zero_add] at h
    rw [add_comm]
    exact h.symm
  apply sub_eq_zero.mp
  simpa only [hc,neg_zero,sub_zero,Pi.neg_apply] using hC τ

lemma CuspPrimitive.cusp_half (x : ℚ) :
    cuspLimit P (x+1/2) = -cuspLimit P x := by
  apply tendsto_nhds_unique (hP.tendsto_cusp _)
  apply (hP.tendsto_cusp x).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := hP.half (vertical x t)
  rw [vertical_coe x ht] at h
  rw [Rat.cast_add,add_right_comm]
  exact h.symm

lemma CuspPrimitive.mu_three_eight (hp : Function.Periodic P 1) :
    μ (oddLimit P) 3 = 2 * μ (oddLimit P) 8 := by
  have hs := hP.symbol hp
  have he := hs.rep (a := 3) (c := 8) (r := 1) (b := 3) (t := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr := hs.rep (a := 1) (c := -8) (r := 0) (b := 1) (t := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [fr_neg_den,hs.odd,fr_zero,hs.zero,sub_zero] at hr
  have ha := hP.cusp_half (-fr 1 8)
  have hb := hP.cusp_half (-fr 3 8)
  rw [show -fr 1 8 + 1/2 = fr 3 8 by norm_num [fr]] at ha
  rw [show -fr 3 8 + 1/2 = fr 1 8 by norm_num [fr]] at hb
  have hodd : oddLimit P (fr 3 8) = oddLimit P (fr 1 8) := by
    unfold oddLimit
    rw [ha,hb]
    ring
  rw [hodd] at he
  unfold μ
  linear_combination hr - he

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
