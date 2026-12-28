import Conjectures.MathEncyclopedia.TunnellConverseOdd.ExactReduction
import OAI.NumberTheory.EllipticRank

/- Necessity of the Tunnell count test uses only the upstream upper
   bound for algebraic rank. No BSD lower theorem is imported here. -/

namespace TunnellUpper

open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem necessary {n : ℕ} (hs : Squarefree n) (ha : IsTriangleArea n) :
    TunnellCounts n := by
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  obtain ⟨k,hk,hr⟩ := ((OAI.NumberTheory.EllipticRank.upper (congruentCurve n)
    (congruentCurve_isElliptic hs.ne_zero)).2 L hL).2
  change Module.rank ℤ (congruentCurve n).Point ≤ (k:Cardinal) at hr
  have hp := ((triangle_iff_positive_rank hs.ne_zero).mp ha).trans hr
  have h1 : 1 ≤ k := by exact_mod_cast hp
  rw [counts_iff_positive_order hs hL,hk]
  exact_mod_cast h1

theorem no_triangle_of_mismatch {n : ℕ} (hs : Squarefree n) (hc : ¬ TunnellCounts n) :
    ¬ IsTriangleArea n := fun h => hc (necessary hs h)

theorem rank_zero_of_mismatch {n : ℕ} (hs : Squarefree n) (hc : ¬ TunnellCounts n) :
    Module.rank ℤ (congruentCurve n).Point = 0 := by
  by_contra hr
  have hp : (1:Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point :=
    Cardinal.one_le_iff_ne_zero.mpr hr
  exact no_triangle_of_mismatch hs hc ((triangle_iff_positive_rank hs.ne_zero).mpr hp)

end TunnellUpper

#print axioms TunnellUpper.necessary
#print axioms TunnellUpper.no_triangle_of_mismatch
#print axioms TunnellUpper.rank_zero_of_mismatch
