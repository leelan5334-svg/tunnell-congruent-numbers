import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspPrimitive
import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareySaw

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
A vertical approach to the rational cusp a/c. For any integral matrix g
of determinant one with first column (a,c), the preimage has height
1/(c^2 t). This identifies the limit without restricting the real part.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

def edgeMatrix (a c r b : ℤ) (h : a*b-r*c = 1) : SL(2,ℤ) :=
  ⟨!![a,r;c,b],by simp [Matrix.det_fin_two,h]⟩

noncomputable def vertical (x : ℚ) (t : ℝ) : ℍ := ofComplex ((x:ℂ)+I*t)

lemma vertical_coe (x : ℚ) {t : ℝ} (ht : 0 < t) :
    (vertical x t : ℂ) = x+I*t := by
  unfold vertical
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]

lemma vertical_im (x : ℚ) {t : ℝ} (ht : 0 < t) : (vertical x t).im = t := by
  change (vertical x t : ℂ).im = t
  rw [vertical_coe x ht]
  simp

lemma cusp_denom (g : SL(2,ℤ)) (hc : g 1 0 ≠ 0) {t : ℝ} (ht : 0 < t) :
    denom (SpecialLinearGroup.mapGL ℝ g⁻¹)
      (vertical (fr (g 0 0) (g 1 0)) t) = -(g 1 0:ℂ)*I*t := by
  rw [denom,mapGL_val_apply,mapGL_val_apply,vertical_coe _ ht]
  have hi : g⁻¹ 1 0 = - g 1 0 := by rw [SpecialLinearGroup.SL2_inv_expl]; rfl
  have hj : g⁻¹ 1 1 = g 0 0 := by rw [SpecialLinearGroup.SL2_inv_expl]; rfl
  rw [hi,hj,fr]
  push_cast
  have h : (g 1 0:ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

lemma preimage_height (g : SL(2,ℤ)) (hc : g 1 0 ≠ 0) {t : ℝ} (ht : 0 < t) :
    (SpecialLinearGroup.mapGL ℝ g⁻¹ • vertical (fr (g 0 0) (g 1 0)) t : ℍ).im =
      ((g 1 0:ℝ)^2*t)⁻¹ := by
  rw [im_smul_eq_div_normSq,mapGL_det_val,abs_one,one_mul,vertical_im _ ht,
    cusp_denom g hc ht,normSq_mul,normSq_mul,normSq_neg,normSq_intCast,normSq_I,
    normSq_ofReal]
  have h : (g 1 0:ℝ) ≠ 0 := by exact_mod_cast hc
  field_simp

lemma cusp_preimage (g : SL(2,ℤ)) (hc : g 1 0 ≠ 0) :
    Tendsto (fun t : ℝ => SpecialLinearGroup.mapGL ℝ g⁻¹ •
      vertical (fr (g 0 0) (g 1 0)) t) (𝓝[>] (0:ℝ)) atImInfty := by
  have h : (g 1 0:ℝ) ≠ 0 := by exact_mod_cast hc
  have he : Tendsto (fun t : ℝ => (g 1 0:ℝ)^2*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ))) :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul ((g 1 0:ℝ)^2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (sq_pos_of_ne_zero h) ht
  rw [atImInfty,tendsto_comap_iff]
  apply (tendsto_inv_nhdsGT_zero.comp he).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (preimage_height g hc ht).symm

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
