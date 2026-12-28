import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspTransport
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspVertical

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Limits at all rational cusps. A choice of a unimodular completion of
the first column is immaterial because it gives the same vertical limit.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

noncomputable def cuspLimit (P : ℂ → ℂ) (x : ℚ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (fun t : ℝ => P ((x:ℂ)+I*t))

lemma cuspLimit_periodic {P : ℂ → ℂ} (hp : Function.Periodic P 1) :
    Function.Periodic (cuspLimit P) 1 := by
  intro x
  unfold cuspLimit
  congr 1
  funext t
  push_cast
  rw [add_right_comm,hp]

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
  {f : CuspForm Γ 2} {P : ℂ → ℂ} (hP : CuspPrimitive f P)
include hP

lemma CuspPrimitive.limit_pair (g : SL(2,ℤ)) (hc : g 1 0 ≠ 0) :
    let x := fr (g 0 0) (g 1 0)
    Tendsto (fun τ : ℍ => P ((SpecialLinearGroup.mapGL ℝ g • τ : ℍ):ℂ))
        atImInfty (𝓝 (cuspLimit P x)) ∧
      Tendsto (fun t : ℝ => P ((x:ℂ)+I*t)) (𝓝[>] (0:ℝ)) (𝓝 (cuspLimit P x)) := by
  intro x
  obtain ⟨C,hC⟩ := hP.translate_limit g
  have hv : Tendsto (fun t : ℝ => P ((x:ℂ)+I*t)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    apply (hC.comp (cusp_preimage g hc)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change P ((SpecialLinearGroup.mapGL ℝ g •
      (SpecialLinearGroup.mapGL ℝ g⁻¹ • vertical x t) : ℍ):ℂ) = _
    rw [map_inv,smul_inv_smul,vertical_coe x ht]
  have he : cuspLimit P x = C := hv.limUnder_eq
  rw [he]
  exact ⟨hC,hv⟩

lemma CuspPrimitive.limit_image (g : SL(2,ℤ)) (hc : g 1 0 ≠ 0) :
    Tendsto (fun τ : ℍ => P ((SpecialLinearGroup.mapGL ℝ g • τ : ℍ):ℂ))
        atImInfty (𝓝 (cuspLimit P (fr (g 0 0) (g 1 0)))) :=
  (hP.limit_pair g hc).1

lemma CuspPrimitive.tendsto_cusp (x : ℚ) :
    Tendsto (fun t : ℝ => P ((x:ℂ)+I*t)) (𝓝[>] (0:ℝ)) (𝓝 (cuspLimit P x)) := by
  obtain ⟨b,r,hr⟩ := rat_reduced x
  let g := edgeMatrix x.num x.den (-r) b (by linear_combination hr)
  have hc : g 1 0 ≠ 0 := by
    change (x.den:ℤ) ≠ 0
    exact_mod_cast x.den_ne_zero
  have he : fr (g 0 0) (g 1 0) = x := fr_self x
  simpa only [he] using (hP.limit_pair g hc).2

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
