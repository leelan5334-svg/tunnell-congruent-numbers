import Conjectures.MathEncyclopedia.TunnellConverseOdd.GaussThetaSplit
import Mathlib.Analysis.Normed.Group.Tannery

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The limit of each finite packet is its phase sum. Uniform domination
comes from the absolutely convergent theta series at i.
-/

open Complex Real Filter Topology
namespace Phase

variable {w : ℝ → ℂ} (hw : Tendsto (fun t => (w t).im) atTop atTop)

include hw in
lemma theta_limit (b : ℝ) :
    Tendsto (fun t => shTheta 0 b (w t)) atTop (𝓝 1) := by
  let f := fun t k => jacobiTheta₂_term k b (w t)
  let g := fun k : ℤ => if k = 0 then (1:ℂ) else 0
  have hsum := (hasSum_jacobiTheta₂_term 0 (show 0 < I.im by simp)).summable.norm
  have hlim (k : ℤ) : Tendsto (fun t => f t k) atTop (𝓝 (g k)) := by
    by_cases hk : k = 0
    · subst k
      simp [f,g,jacobiTheta₂_term]
    rw [show g k = 0 by simp [g,hk]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hk' : (k:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hneg : -π * (k:ℝ)^2 < 0 := mul_neg_of_neg_of_pos (by exact neg_lt_zero.mpr pi_pos)
      (sq_pos_of_ne_zero hk')
    simp only [f,norm_jacobiTheta₂_term,ofReal_im,mul_zero,sub_zero]
    exact Real.tendsto_exp_atBot.comp (hw.const_mul_atTop_of_neg hneg)
  have hbound : ∀ᶠ t in atTop, ∀ k : ℤ, ‖f t k‖ ≤ ‖jacobiTheta₂_term k 0 I‖ := by
    filter_upwards [hw.eventually (eventually_ge_atTop 1)] with t ht k
    simp only [f,norm_jacobiTheta₂_term,ofReal_im,mul_zero,sub_zero,I_im,zero_im,
      Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left ht
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _))
  have H := tendsto_tsum_of_dominated_convergence (f := f) (g := g) hsum hlim hbound
  simpa [shTheta,jacobiTheta₂,f,g] using H

include hw in
theorem packet_limit (a : ℤ) (m : ℕ) :
    Tendsto (fun t => packet a m (w t)) atTop (𝓝 (finitePhase a m)) := by
  unfold packet finitePhase
  apply tendsto_finsetSum
  intro j _
  simpa only [mul_one] using (theta_limit hw (-(j.val/(m:ℝ)))).const_mul (term a m j)

end Phase

end Conjectures.MathEncyclopedia.TunnellConverseOdd
