import Conjectures.MathEncyclopedia.TunnellConverseOdd.ExactReduction
import standalone.Decision
import OAI.NumberTheory.BSD.RADCOM

/- Optional stronger local corollary. The two template proofs in TunnellBoth
   need only the lower bound. This criterion also uses the upper bound. -/
namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem counts_iff_triangle {n : ℕ} (hs : Squarefree n) :
    TunnellCounts n ↔ IsTriangleArea n := by
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  obtain ⟨a,ha,hr⟩ := (OAI.NumberTheory.BSD.RADCOM.main (congruentCurve n)
    (congruentCurve_isElliptic hs.ne_zero)).2 L hL
  change Module.rank ℤ (congruentCurve n).Point = (a : Cardinal) at hr
  rw [counts_iff_positive_order hs hL,triangle_iff_positive_rank hs.ne_zero,ha,hr]
  norm_cast

theorem odd_criterion {n : ℕ} (hs : Squarefree n) (ho : Odd n) :
    2 * (tunnellOddSet n 32).ncard = (tunnellOddSet n 8).ncard ↔ IsTriangleArea n :=
  (tunnellCounts_odd ho).symm.trans (counts_iff_triangle hs)

theorem even_criterion {n : ℕ} (hs : Squarefree n) (he : Even n) :
    2 * (tunnellEvenSet n 64).ncard = (tunnellEvenSet n 16).ncard ↔ IsTriangleArea n :=
  (tunnellCounts_even he).symm.trans (counts_iff_triangle hs)

/-- The executable test on arbitrary natural numbers, excluding zero. -/
theorem decision_iff (n : ℕ) :
    TunnellDecision.isCongruent n = true ↔ 0 < n ∧ IsTriangleArea n :=
  TunnellDecision.decision_of_criterion (fun _ hs => counts_iff_triangle hs) n

#print axioms decision_iff
#print axioms counts_iff_triangle
#print axioms odd_criterion
#print axioms even_criterion

end Conjectures.MathEncyclopedia.TunnellConverseOdd
