import standalone.FamilyConsequences
import standalone.RankUpper

/- The actual triangles are elementary constructions. The external
   rank upper bound proves necessity of the count equality for them. -/

namespace TunnellFamily
open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem unbounded_counted (B d r : ℕ) (ho : Odd d) (hd : Squarefree d)
    (hr : r < 8) (h4 : r % 4 ≠ 0) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ n % 8 = r ∧ Squarefree n ∧
      TunnellCounts n ∧ (hypotenuses n).Infinite := by
  obtain ⟨n,hb,hdiv,hres,hs,hi⟩ := unbounded_in_class B d r ho hd hr h4
  have ha := (triangle_iff_infinitely_many hs.ne_zero).mpr hi
  exact ⟨n,hb,hdiv,hres,hs,TunnellUpper.necessary hs ha,hi⟩

end TunnellFamily

#print axioms TunnellFamily.unbounded_counted
