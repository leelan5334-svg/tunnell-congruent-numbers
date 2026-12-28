import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralValue
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Analytic.Order

/- The leading Dirichlet coefficient excludes the identically zero
   function. Analytic continuation then gives finite order everywhere. -/

namespace TunnellParity

open Conjectures.MathEncyclopedia.TunnellConverseOdd
open Complex CongruenceSubgroup Filter
open scoped Topology MatrixGroups

private lemma normalized_limit {M : ℕ} [NeZero M] (F : CuspForm (Gamma0 M) 2)
    (h₁ : (UpperHalfPlane.qExpansion 1 F).coeff 1 = 1) :
    Tendsto (fun x : ℝ => ModularForm.L (by norm_num : (0 : ℤ) < 2) F (x : ℂ))
      atTop (𝓝 1) := by
  let a : ℕ → ℂ := fun k => (UpperHalfPlane.qExpansion 1 F).coeff k
  have hw : Subgroup.strictWidthInfty (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) = 1 := by
    refine Subgroup.strictWidthInfty_eq_one_of_T_mem ?_
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hsum (x : ℝ) (hx : 2 < x) :
      HasSum (LSeries.term a (x : ℂ)) (ModularForm.L (by norm_num : (0 : ℤ) < 2) F x) := by
    have h := CuspForm.hasSum_L (hk := (by norm_num : (0 : ℤ) < 2)) F (s := (x : ℂ))
      (by norm_num; linarith)
    rw [hw] at h
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hterm : LSeries.term a (x : ℂ) = fun k => a k / (k : ℂ) ^ (x : ℂ) :=
      funext (LSeries.term_of_ne_zero' hx' a)
    rw [hterm]
    simpa only [a,ofReal_one,one_cpow,one_mul] using h
  have hconv : LSeriesSummable a ((3 : ℝ) : ℂ) := (hsum 3 (by norm_num)).summable
  have hlim := LSeries.tendsto_atTop (lt_of_le_of_lt hconv.abscissaOfAbsConv_le
    (EReal.coe_lt_top _))
  rw [show a 1 = 1 from h₁] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  exact (hsum x hx).tsum_eq

/-- Along the positive real axis the normalized entire L-function tends to one. -/
theorem curve_tendsto_one {n : ℕ} (hs : Squarefree n) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) :
    Tendsto (fun x : ℝ => L (x : ℂ)) atTop (𝓝 1) := by
  by_cases he : Even n
  · obtain ⟨m,rfl,hs',ho⟩ := squarefree_even_factor hs he
    let _ : NeZero m := ⟨hs'.ne_zero⟩
    rw [hL.unique (hasProd_congruentCurve_fCongruentEven hs' ho)]
    apply normalized_limit
    rw [qExpansion_fCongruentEven_coeff hs' ho,congruentCoeff_one,Int.cast_one]
  · let _ : NeZero n := ⟨hs.ne_zero⟩
    have ho := Nat.not_even_iff_odd.mp he
    rw [hL.unique (hasProd_congruentCurve_fCongruentOdd hs ho)]
    apply normalized_limit
    rw [qExpansion_fCongruentOdd_coeff hs ho,congruentCoeff_one,Int.cast_one]

theorem finite_order_at {n : ℕ} (hs : Squarefree n) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) (z : ℂ) :
    ∃ k : ℕ, analyticOrderAt L z = (k : ℕ∞) := by
  have hf : analyticOrderAt L z ≠ ⊤ := by
    rw [ne_eq,AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hL.1.analyticAt]
    intro hz
    have hlim := curve_tendsto_one hs hL
    rw [hz] at hlim
    exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)
  exact ⟨_,(ENat.natCast_toNat_eq_self.mpr hf).symm⟩

theorem finite_order {n : ℕ} (hs : Squarefree n) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) :
    ∃ k : ℕ, analyticOrderAt L 1 = (k : ℕ∞) :=
  finite_order_at hs hL 1

end TunnellParity

#print axioms TunnellParity.finite_order
