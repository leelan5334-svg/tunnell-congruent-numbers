import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspLimit
import Conjectures.MathEncyclopedia.TunnellConverseOdd.Manin32

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Period differences for level 32. Two matrices with the same bottom
row up to a unit modulo 32 give translates differing by a constant.
Evaluate the constant at infinity and after applying S.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

lemma slash_same_edge (f : CuspForm (Gamma0 32) 2) (g g' : SL(2,ℤ))
    (h : 32 ∣ g 1 0*g' 1 1-g' 1 0*g 1 1) :
    (f : ℍ → ℂ) ∣[(2:ℤ)] SpecialLinearGroup.mapGL ℝ g =
      (f : ℍ → ℂ) ∣[(2:ℤ)] SpecialLinearGroup.mapGL ℝ g' := by
  have hm : g * g'⁻¹ ∈ Gamma0 32 := by
    rw [Gamma0_mem]
    have he : (g*g'⁻¹) 1 0 = g 1 0*g' 1 1-g' 1 0*g 1 1 := by
      change (g.val * (g'⁻¹).val) 1 0 = _
      rw [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl]
      change g 1 0 * g' 1 1 + g 1 1 * (-g' 1 0) = _
      ring
    rw [he,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have hf : (f : ℍ → ℂ) ∣[(2:ℤ)] SpecialLinearGroup.mapGL ℝ (g*g'⁻¹) = (f : ℍ → ℂ) :=
    f.slash_action_eq' _ ⟨g*g'⁻¹,hm,rfl⟩
  conv_lhs => rw [← inv_mul_cancel_right g g',map_mul,SlashAction.slash_mul,hf]

lemma mapGL_det_pos (g : SL(2,ℤ)) : 0 < (SpecialLinearGroup.mapGL ℝ g).val.det := by
  change 0 < (SpecialLinearGroup.mapGL ℝ g).det.val
  rw [mapGL_det_val]
  exact one_pos

lemma mul_S_first (g : SL(2,ℤ)) (i : Fin 2) :
    (g * ModularGroup.S) i 0 = g i 1 := by
  change (g.val * !![(0:ℤ), -1; 1, 0]) i 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two]

variable {f : CuspForm (Gamma0 32) 2} {P : ℂ → ℂ} (hP : CuspPrimitive f P)
include hP

lemma CuspPrimitive.moved_constant (g g' : SL(2,ℤ))
    (h : 32 ∣ g 1 0*g' 1 1-g' 1 0*g 1 1) :
    ∃ C : ℂ, ∀ τ : ℍ, P ((SpecialLinearGroup.mapGL ℝ g • τ : ℍ):ℂ) -
      P ((SpecialLinearGroup.mapGL ℝ g' • τ : ℍ):ℂ) = C := by
  have hd := hP.moved_deriv (mapGL_det_pos g)
  rw [slash_same_edge f g g' h] at hd
  obtain ⟨C,hC⟩ := primitive_constant hd (hP.moved_deriv (mapGL_det_pos g'))
  exact ⟨C,fun τ => by simpa only [moved_coe] using hC τ⟩

lemma CuspPrimitive.limit_constant {g g' : SL(2,ℤ)} {C : ℂ}
    (hc : g 1 0 ≠ 0) (hc' : g' 1 0 ≠ 0)
    (hC : ∀ τ : ℍ, P ((SpecialLinearGroup.mapGL ℝ g • τ : ℍ):ℂ) -
      P ((SpecialLinearGroup.mapGL ℝ g' • τ : ℍ):ℂ) = C) :
    cuspLimit P (fr (g 0 0) (g 1 0)) - cuspLimit P (fr (g' 0 0) (g' 1 0)) = C := by
  apply tendsto_nhds_unique ((hP.limit_image g hc).sub (hP.limit_image g' hc'))
  apply tendsto_const_nhds.congr'
  filter_upwards with τ
  exact (hC τ).symm

lemma CuspPrimitive.edge_equal (g g' : SL(2,ℤ))
    (hc : g 1 0 ≠ 0) (hc' : g' 1 0 ≠ 0) (hb : g 1 1 ≠ 0) (hb' : g' 1 1 ≠ 0)
    (h : 32 ∣ g 1 0*g' 1 1-g' 1 0*g 1 1) :
    cuspLimit P (fr (g 0 0) (g 1 0)) - cuspLimit P (fr (g 0 1) (g 1 1)) =
    cuspLimit P (fr (g' 0 0) (g' 1 0)) - cuspLimit P (fr (g' 0 1) (g' 1 1)) := by
  obtain ⟨C,hC⟩ := hP.moved_constant g g' h
  have h₀ := hP.limit_constant hc hc' hC
  have h₁ := hP.limit_constant (g := g*ModularGroup.S) (g' := g'*ModularGroup.S) (C := C)
    (by rwa [mul_S_first]) (by rwa [mul_S_first]) (fun τ => by
      rw [map_mul,map_mul,mul_smul,mul_smul]
      exact hC _)
  simp only [mul_S_first] at h₁
  linear_combination h₀ - h₁

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
