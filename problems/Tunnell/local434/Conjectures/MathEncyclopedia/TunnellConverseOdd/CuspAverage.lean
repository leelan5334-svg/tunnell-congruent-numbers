import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspLimit
import Conjectures.MathEncyclopedia.TunnellConverseOdd.DiscFourier

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Character averages of a primitive on vertical lines. Differentiate the
finite sum before passing to either endpoint.
-/

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold

namespace Farey

noncomputable def avgPrimitive (P : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  average n (quadDisc n) (fun x => P (z+(x:ℂ)))

lemma vertical_infty (x : ℚ) : Tendsto (vertical x) atTop atImInfty := by
  rw [atImInfty,tendsto_comap_iff]
  apply tendsto_id.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (vertical_im x ht).symm

lemma average_tendsto {l : Filter ℝ} {F : ℝ → ℚ → ℂ} {G : ℚ → ℂ}
    (n N : ℕ) (h : ∀ x : ℚ, Tendsto (fun t => F t x) l (𝓝 (G x))) :
    Tendsto (fun t => average n N (F t)) l (𝓝 (average n N G)) := by
  unfold average
  exact tendsto_finsetSum _ fun i _ => (h (fr i N)).const_mul (discChar n i:ℂ)

variable {P : ℂ → ℂ} (hP : CuspPrimitive fCM P)
include hP

lemma CuspPrimitive.avg_infty (n : ℕ) :
    Tendsto (fun t : ℝ => avgPrimitive P n (I*t)) atTop (𝓝 0) := by
  have hz : average n (quadDisc n) (fun _ => (0:ℂ)) = 0 := by simp [average]
  rw [← hz]
  refine average_tendsto n _ (F := fun t x => P (I*t+(x:ℂ))) fun x => ?_
  apply (hP.vanish.comp (vertical_infty x)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Function.comp_apply,vertical_coe x ht,add_comm]

lemma CuspPrimitive.avg_zero (n : ℕ) :
    Tendsto (fun t : ℝ => avgPrimitive P n (I*t)) (𝓝[>] (0:ℝ))
      (𝓝 (average n (quadDisc n) (cuspLimit P))) := by
  refine average_tendsto n _ (F := fun t x => P (I*t+(x:ℂ))) fun x => ?_
  apply (hP.tendsto_cusp x).congr'
  filter_upwards with t
  rw [add_comm]

lemma CuspPrimitive.shift_deriv (z : ℂ) (hz : 0 < z.im) (x : ℚ) :
    HasDerivAt (fun w : ℂ => P (w+(x:ℂ))) (fCM (ofComplex (z+(x:ℂ)))) z := by
  have ht : 0 < (z+(x:ℂ)).im := by simpa using hz
  have hd : HasDerivAt P (fCM (ofComplex (z+(x:ℂ)))) (z+(x:ℂ)) := by
    simpa only [ofComplex_apply_of_im_pos ht] using hP.deriv (ofComplex (z+(x:ℂ)))
  simpa only [Function.comp_def,mul_one] using hd.comp z ((hasDerivAt_id' z).add_const (x:ℂ))

lemma CuspPrimitive.avg_deriv (n : ℕ) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (avgPrimitive P n) (cmAverage n z) z := by
  unfold avgPrimitive cmAverage average
  exact HasDerivAt.fun_sum (A := fun i : ℕ => fun w : ℂ =>
      (discChar n i:ℂ)*P (w+(fr i (quadDisc n):ℂ)))
    fun i _ => (hP.shift_deriv z hz (fr i (quadDisc n))).const_mul (discChar n i:ℂ)

lemma CuspPrimitive.vertical_deriv (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => avgPrimitive P n (I*y)) (cmAverage n (I*t)*I) t := by
  have h := hP.avg_deriv n (I*t) (by simpa using ht)
  have hd : HasDerivAt (fun y : ℂ => I*y) I (t:ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (t:ℂ)).const_mul I
  exact (h.comp (t:ℂ) hd).comp_ofReal

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
