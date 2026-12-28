import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspCentral
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CMFricke

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Fricke reflection of the primitive. For the lower triangular matrix g
with bottom row (8s, 1), the Fricke involution sends g(it) to
−s/4 + i/(32t). Thus a vertical limit at −s/4 suffices.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

private lemma fricke_im (τ : ℍ) : 0 < (-1 / (32 * (τ:ℂ))).im := by
  rw [show -1 / (32 * (τ:ℂ)) = (-(32 * (τ:ℂ)))⁻¹ by rw [inv_neg]; ring, Complex.inv_im]
  have he : (-(32 * (τ:ℂ))).im = -32 * τ.im := by simp
  rw [he,neg_mul,neg_neg]
  exact div_pos (mul_pos (by norm_num) τ.im_pos)
    (Complex.normSq_pos.mpr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) τ.ne_zero)))

variable {P : ℂ → ℂ} (hP : CuspPrimitive fCM P)

set_option maxHeartbeats 600000 in
include hP in
lemma CuspPrimitive.fricke_constant :
    ∃ C : ℂ, ∀ τ : ℍ, P τ + P (-1/(32*(τ:ℂ))) = C := by
  have hd (τ : ℍ) : HasDerivAt (fun z : ℂ => P (-1/(32*z))) (-fCM τ) (τ:ℂ) := by
    have hg := (hasDerivAt_const (τ:ℂ) (-1:ℂ)).fun_div
      ((hasDerivAt_id' (τ:ℂ)).const_mul 32) (mul_ne_zero (by norm_num) τ.ne_zero)
    have hh : HasDerivAt P (-32 * (τ:ℂ)^2 * fCM τ) (-1/(32*(τ:ℂ))) := by
      have h := hP.deriv (ofComplex (-1/(32*(τ:ℂ))))
      rw [fCM_fricke,ofComplex_apply_of_im_pos (fricke_im τ)] at h
      exact h
    have hx := hh.comp (τ:ℂ) hg
    have he : -32 * (τ:ℂ)^2 * fCM τ *
        ((0 * (32 * (τ:ℂ)) - -1 * (32 * 1)) / (32 * (τ:ℂ))^2) = -fCM τ := by
      field_simp [τ.ne_zero]
      ring
    rw [he] at hx
    exact hx
  have hd' (τ : ℍ) : HasDerivAt (fun z : ℂ => -P (-1/(32*z))) (fCM τ) (τ:ℂ) := by
    have h := (hd τ).neg
    rw [neg_neg] at h
    exact h
  obtain ⟨C,hC⟩ := primitive_constant hP.deriv hd'
  exact ⟨C,fun τ => by simpa only [sub_neg_eq_add] using hC τ⟩

private def unipotent (s : ℤ) := edgeMatrix 1 (8*s) 0 1 (by ring)

private lemma fricke_vertical (s : ℤ) {t : ℝ} (ht : 0 < t) :
    -1/(32*((SpecialLinearGroup.mapGL ℝ (unipotent s) • vertical 0 t : ℍ):ℂ)) =
      (fr (-s) 4:ℂ) + I*((((32:ℝ)*t)⁻¹:ℝ):ℂ) := by
  rw [coe_smul_of_det_pos (mapGL_det_pos _),num,denom,
    mapGL_val_apply,mapGL_val_apply,mapGL_val_apply,mapGL_val_apply]
  simp only [vertical_coe _ ht,unipotent,edgeMatrix,fr]
  norm_num
  rw [← mul_div_assoc,div_div_eq_mul_div]
  have h : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  field_simp [I_ne_zero]
  linear_combination (-4:ℂ) * I_sq

include hP in
lemma CuspPrimitive.fricke_cusps {C : ℂ} (hC : ∀ τ : ℍ, P τ + P (-1/(32*(τ:ℂ))) = C)
    {s : ℤ} (hs : s ≠ 0) :
    cuspLimit P (fr 1 (8*s)) + cuspLimit P (fr (-s) 4) = C := by
  have hc : unipotent s 1 0 ≠ 0 := mul_ne_zero (by decide : (8:ℤ) ≠ 0) hs
  have ht : Tendsto (fun t : ℝ => (32*t)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 32))
  have hu := ((hP.limit_image _ hc).comp (vertical_infty 0)).add
    ((hP.tendsto_cusp (fr (-s) 4)).comp ht)
  apply tendsto_nhds_unique hu
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  simp only [Function.comp_apply]
  rw [← fricke_vertical s ht']
  exact (hC _).symm

include hP in
theorem CuspPrimitive.mu_four_eight : μ (oddLimit P) 4 = μ (oddLimit P) 8 := by
  obtain ⟨C,hC⟩ := hP.fricke_constant
  have ha := hP.fricke_cusps hC (s := 1) (by decide)
  have hb := hP.fricke_cusps hC (s := -1) (by decide)
  rw [mul_one,fr_neg] at ha
  rw [mul_neg_one,fr_neg_den,neg_neg] at hb
  unfold μ oddLimit
  linear_combination hb - ha

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
