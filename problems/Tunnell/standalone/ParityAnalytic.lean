import standalone.ParityOrder
import standalone.ParityMellin
import standalone.ParitySigns
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralCriterion

/- The leading term at the centre of the L-function recovers the root
   number. In the positive-sign cases a zero has order at least two.
   This part uses no theorem about algebraic rank. -/

namespace TunnellParity

open Conjectures.MathEncyclopedia.TunnellConverseOdd
open Complex CongruenceSubgroup Filter
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Topology

private lemma cusp_L_eq {M : ℕ} [NeZero M] (F : CuspForm (Gamma0 M) 2)
    (hw : (0:ℤ) < 2) {z : ℂ} (hz : z ≠ 0) :
    ModularForm.L hw F z = ModularForm.Λ hw F z * (2 / Gammaℂ z) := by
  -- The newer definition explicitly updates the value at zero.
  calc
    _ = Function.update (ModularForm.L hw F) 0 0 z := (Function.update_of_ne hz ..).symm
    _ = _ := by simp only [ModularForm.L,Function.update_of_ne hz]

private lemma multiply_factors (a b c d u v : ℂ) (h : a*b = c*d) :
    a*v*(b*u) = c*u*(d*v) := by
  linear_combination u*v*h

private lemma remove_factor {m g ε : ℂ} {k : ℕ} (hm : m ≠ 0) (hg : g ≠ 0)
    (hp : m*g = ε*m*g*(-1)^k) : (-1:ℂ)^k = ε := by
  have ep : (1:ℂ) = ε * (-1:ℂ)^k := by
    apply mul_left_cancel₀ (mul_ne_zero hm hg)
    linear_combination hp
  have hsq : ((-1:ℂ)^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination (-1:ℂ)^k * ep + ε * hsq

set_option maxHeartbeats 500000 in
private theorem sign_at_order {M : ℕ} [NeZero M] (F : CuspForm (Gamma0 M) 2)
    (ε : ℂ) (hfr : ∀ τ : ℍ,
      F (UpperHalfPlane.ofComplex (-1 / ((M : ℂ) * (τ : ℂ)))) =
        -ε * ((M : ℂ) * (τ : ℂ)^2) * F τ) {k : ℕ}
    (hk : analyticOrderAt (ModularForm.L (by norm_num : (0:ℤ)<2) F) 1 = (k:ℕ∞)) :
    (-1:ℂ)^k = ε := by
  have hw : (0:ℤ) < 2 := by norm_num
  let U : ℂ → ℂ := fun z => 2 / Gammaℂ z
  have hU : Continuous U := by
    unfold U
    simp only [div_eq_mul_inv]
    exact continuous_const.mul Complex.differentiable_Gammaℂ_inv.continuous
  have h1 : U 1 ≠ 0 := by
    unfold U
    rw [Gammaℂ_one]
    exact div_ne_zero two_ne_zero (div_ne_zero one_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hM : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let A : ℂ → ℂ := fun z => (M:ℂ)^z * U (2-z)
  let B : ℂ → ℂ := fun z => ε * (M:ℂ) * U z
  have hA : ContinuousAt A 1 :=
    ((continuous_id.const_cpow (Or.inl hM)).mul
      (hU.comp (continuous_const.sub continuous_id))).continuousAt
  have hB : ContinuousAt B 1 := (continuous_const.mul hU).continuousAt
  have he : ∀ᶠ z in 𝓝 (1:ℂ),
      A z * ModularForm.L hw F z = B z * ModularForm.L hw F (2-z) := by
    have hn : ∀ᶠ z in 𝓝 (1:ℂ), z ≠ 0 := eventually_ne_nhds one_ne_zero
    have hn' : ∀ᶠ z in 𝓝 (1:ℂ), z ≠ 2 := eventually_ne_nhds (by norm_num)
    filter_upwards [hn,hn'] with z hz hz'
    have ht : 2-z ≠ 0 := sub_ne_zero.mpr hz'.symm
    rw [cusp_L_eq F hw hz,cusp_L_eq F hw ht]
    change (M:ℂ)^z * U (2-z) * (ModularForm.Λ hw F z * U z) =
      ε * (M:ℂ) * U z * (ModularForm.Λ hw F (2-z) * U (2-z))
    exact multiply_factors _ _ _ _ _ _ (completed_reflection F ε hfr z)
  have hf : AnalyticAt ℂ (ModularForm.L hw F) 1 := (CuspForm.differentiable_L (hk := hw) (f := F)).analyticAt _
  have hp := order_sign hf hk hA hB he
  change (M:ℂ)^(1:ℂ) * U (2-1) = ε * (M:ℂ) * U 1 * (-1:ℂ)^k at hp
  rw [Complex.cpow_one,show (2:ℂ)-1 = 1 by norm_num] at hp
  exact remove_factor hM h1 hp

theorem analytic_sign {n : ℕ} (hs : Squarefree n) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) {k : ℕ} (hk : analyticOrderAt L 1 = (k:ℕ∞)) :
    (-1:ℂ)^k = sign n := by
  by_cases he : Even n
  · obtain ⟨m,rfl,hf,ho⟩ := squarefree_even_factor hs he
    let _ : NeZero m := ⟨hf.ne_zero⟩
    rw [hL.unique (hasProd_congruentCurve_fCongruentEven hf ho)] at hk
    exact sign_at_order (fCongruentEven m) _ (even_fricke ho) hk
  · let _ : NeZero n := ⟨hs.ne_zero⟩
    have ho := Nat.not_even_iff_odd.mp he
    rw [hL.unique (hasProd_congruentCurve_fCongruentOdd hs ho)] at hk
    exact sign_at_order (fCongruentOdd n) _ (odd_fricke ho) hk

theorem order_parity {n : ℕ} (hs : Squarefree n) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) {k : ℕ} (hk : analyticOrderAt L 1 = (k:ℕ∞)) :
    Odd k ↔ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  rw [← neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℂ) ≠ 1),analytic_sign hs hL hk]
  unfold sign
  split <;> rename_i h <;> norm_num [h]

end TunnellParity

#print axioms TunnellParity.analytic_sign
#print axioms TunnellParity.order_parity
