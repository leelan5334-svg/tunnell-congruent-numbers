import standalone.FamilyUpper
import standalone.ShortConclusion

/- Positive rank gives infinitely many distinct hypotenuses. The short
   model lower bound also supplies two independent points in the even
   analytic order cases. The upper bound alone is used in FamilyUpper. -/

namespace TunnellFamily
open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem counts_iff_infinite {n : ℕ} (hs : Squarefree n) :
    TunnellCounts n ↔ (hypotenuses n).Infinite :=
  (show TunnellCounts n ↔ IsTriangleArea n from
    ⟨both_goals_iff.mp TunnellShortModel.original_goals n hs, TunnellUpper.necessary hs⟩).trans
    (triangle_iff_infinitely_many hs.ne_zero)

theorem unbounded_independent (B d r : ℕ) (ho : Odd d) (hd : Squarefree d)
    (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ n % 8 = r ∧ Squarefree n ∧
      TunnellCounts n ∧ (hypotenuses n).Infinite ∧
      ∃ P : Fin 2 → (congruentCurve n).Point, LinearIndependent ℤ P := by
  obtain ⟨n,hb,hdiv,hres,hs,hc,hi⟩ := unbounded_counted B d r ho hd (by omega) (by omega)
  exact ⟨n,hb,hdiv,hres,hs,hc,hi,TunnellShortModel.independent_pair hs (by omega) hc⟩

end TunnellFamily

#print axioms TunnellFamily.counts_iff_infinite
#print axioms TunnellFamily.unbounded_independent
