import standalone.ParityConsequences
import OAI.NumberTheory.BSD.RADCOM.HasOrder

/- Specialize the short-model statement to y² = x³ - n² x.
   This file imports its definition only. Analytic finiteness is proved
   locally and no upper bound on the rank is required. -/

namespace TunnellShortModel

open Conjectures.MathEncyclopedia.TunnellConverseOdd
open OAI.NumberTheory.BSD.RADCOM
open TunnellParity

theorem independent_of_order (short : LowerShort) {n : ℕ} (hs : Squarefree n)
    {L : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L) {k : ℕ} (hp : 0 < k)
    (hk : analyticOrderAt L 1 = (k:ℕ∞)) :
    ∃ P : Fin k → (congruentCurve n).Point, LinearIndependent ℤ P := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne_zero
  have hd : 4*(-((n:ℤ)^2))^3 + 27*(0:ℤ)^2 ≠ 0 := by
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact mul_ne_zero (by decide) (pow_ne_zero 3 (neg_ne_zero.mpr (pow_ne_zero 2 hn)))
  let W : Curve := ⟨-((n:ℤ)^2),0,hd⟩
  have model : W.weier ℚ = congruentCurve n := by
    simp [W,Curve.weier,Curve.integral,WeierstrassCurve.map,congruentCurve]
  have ho : HasOrder W k := by
    refine ⟨congruentCurve n,congruentCurve_isElliptic hs.ne_zero,1,?_,L,hL,hk⟩
    rw [one_smul]
    exact model.symm
  obtain ⟨P,hP⟩ := short W k hp ho
  have hi : LinearIndependent ℤ P :=
    Fintype.linearIndependent_iff.mpr fun v hv => congrFun (hP v hv)
  let e := W.pointEquiv ℚ
  have hq : ∃ Q : Fin k → (W.weier ℚ).toAffine.Point, LinearIndependent ℤ Q :=
    ⟨_,hi.map' e.toIntLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)⟩
  rw [model] at hq
  exact hq

theorem points_of_lower (short : LowerShort) {n : ℕ} (hs : Squarefree n)
    {L : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L) {r : ℕ} (hr : 0 < r)
    (ho : (r:ℕ∞) ≤ analyticOrderAt L 1) :
    ∃ P : Fin r → (congruentCurve n).Point, LinearIndependent ℤ P := by
  obtain ⟨k,hk⟩ := finite_order hs hL
  have le : r ≤ k := by exact_mod_cast ho.trans_eq hk
  obtain ⟨P,hi⟩ := independent_of_order short hs hL (hr.trans_le le) hk
  exact ⟨_,hi.comp (Fin.castLEEmb le) (Fin.castLEEmb le).injective⟩

theorem central_rank (short : LowerShort) : CentralRankOne := by
  intro n hs L hL hpos
  obtain ⟨P,hi⟩ := points_of_lower short hs hL (by decide : 0 < 1) (by simpa using hpos)
  simpa using hi.cardinal_le_rank

theorem both_goals (short : LowerShort) : OddGoal ∧ EvenGoal :=
  both_goals_of_rank (central_rank short)

theorem two_points (short : LowerShort) {n : ℕ} (hs : Squarefree n)
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) (hc : TunnellCounts n) :
    ∃ P : Fin 2 → (congruentCurve n).Point, LinearIndependent ℤ P := by
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  exact points_of_lower short hs hL (by decide) (by simpa using (counts_iff_order_two hs hn hL).mp hc)

end TunnellShortModel

#print axioms TunnellShortModel.points_of_lower
#print axioms TunnellShortModel.both_goals
#print axioms TunnellShortModel.two_points
