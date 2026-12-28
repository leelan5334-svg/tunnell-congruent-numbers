import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspPrimitive
import Mathlib.NumberTheory.ModularForms.LFunction

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The integral at s = 1 really converges, by the strong functional
equation of a cusp form. Extend the primitive continuously only at the
one missing endpoint before using the fundamental theorem of calculus.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

open MeasureTheory

namespace Farey

lemma integral_from_limits {F f : ℝ → ℂ} {a b : ℂ}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt F (f t) t)
    (hi : IntegrableOn f (Set.Ioi 0))
    (h₀ : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a)) (hTop : Tendsto F atTop (𝓝 b)) :
    (∫ t in Set.Ioi 0, f t) = b-a := by
  let G := Function.update F 0 a
  have hg : G 0 = a := Function.update_self _ _ _
  have he (t : ℝ) (ht : 0 < t) : G t = F t := Function.update_of_ne ht.ne' a F
  have hc : ContinuousWithinAt G (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,hg]
    exact h₀.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (he t ht).symm)
  have hd' (x : ℝ) (hx : x ∈ Set.Ioi (0:ℝ)) : HasDerivAt G (f x) x := by
    apply (hd x hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show 0 < x from hx)] with t ht using he t ht
  have ht : Tendsto G atTop (𝓝 b) := by
    apply hTop.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (he t ht).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd' hi ht,hg]

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

lemma cusp_integrable (f : CuspForm Γ 2) :
    IntegrableOn (fun t : ℝ => f (ofComplex (I*t))) (Set.Ioi (0:ℝ)) := by
  have h : MellinConvergent (fun t : ℝ => f (ofComplex (I*t))) 1 :=
    ((CuspForm.isStrongFEPair (by norm_num : (0:ℤ) < 2) f).hasMellin 1).1
  simpa only [MellinConvergent,sub_self,cpow_zero,one_smul] using h

theorem cusp_completed_at_one (f : CuspForm Γ 2) {F : ℝ → ℂ} {a b : ℂ}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt F (f (ofComplex (I*t))) t)
    (h₀ : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a)) (hTop : Tendsto F atTop (𝓝 b)) :
    ModularForm.Λ (by norm_num : (0:ℤ) < 2) f 1 = b-a := by
  rw [CuspForm.Λ_eq_mellin,mellin]
  simp only [sub_self,cpow_zero,one_smul]
  exact integral_from_limits hd (cusp_integrable f) h₀ hTop

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
