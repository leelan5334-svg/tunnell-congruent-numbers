import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace TunnellParity

/-- Reflection about 1 relates the multipliers through the parity of the vanishing order.
    The multipliers only need to be continuous at the centre. -/
theorem order_sign {f A B : ℂ → ℂ} {k : ℕ} (hf : AnalyticAt ℂ f 1)
    (hk : analyticOrderAt f 1 = (k : ℕ∞)) (ha : ContinuousAt A 1) (hb : ContinuousAt B 1)
    (he : ∀ᶠ z in 𝓝 (1:ℂ), A z * f z = B z * f (2-z)) :
    A 1 = B 1 * (-1:ℂ)^k := by
  obtain ⟨g,hg,hg₁,hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hk
  simp only [smul_eq_mul] at hfg
  have href : Tendsto (fun z : ℂ => 2-z) (𝓝 1) (𝓝 1) := by
    have h : ContinuousAt (fun z : ℂ => 2-z) 1 := continuousAt_const.sub continuousAt_id
    simpa only [show (2:ℂ)-1 = 1 by ring] using h.tendsto
  have hcancel : (fun z => A z * g z) =ᶠ[𝓝[≠] (1:ℂ)]
      fun z => B z * (-1:ℂ)^k * g (2-z) := by
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
      hfg.filter_mono nhdsWithin_le_nhds,
      (href.eventually hfg).filter_mono nhdsWithin_le_nhds] with z hz h h₁ h₂
    change z ≠ 1 at hz
    change f (2-z) = (2-z-1)^k * g (2-z) at h₂
    rw [h₁,h₂,show (2:ℂ)-z-1 = -1*(z-1) by ring,mul_pow] at h
    apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr hz))
    calc
      _ = A z * ((z-1)^k * g z) := by ring
      _ = B z * ((-1)^k * (z-1)^k * g (2-z)) := h
      _ = _ := by ring
  have hleft : Tendsto (fun z => A z * g z) (𝓝[≠] (1:ℂ)) (𝓝 (A 1 * g 1)) :=
    (ha.mul hg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun z => B z * (-1:ℂ)^k * g (2-z)) (𝓝[≠] (1:ℂ))
      (𝓝 (B 1 * (-1:ℂ)^k * g 1)) :=
    ((hb.tendsto.mul tendsto_const_nhds).mul
      (hg.continuousAt.tendsto.comp href)).mono_left nhdsWithin_le_nhds
  exact mul_right_cancel₀ hg₁ (tendsto_nhds_unique (hleft.congr' hcancel) hright)

end TunnellParity

#print axioms TunnellParity.order_sign
