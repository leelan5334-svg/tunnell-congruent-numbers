import standalone.PrimeClasses
import standalone.RankUpper
import standalone.FamilyUpper
import standalone.Decision

/- The only external input here is the upper bound on algebraic rank.
   It turns the elementary count mismatch into a genuine nonexistence result. -/

namespace TunnellPrime
open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem no_area {n : ℕ} (h : Obstruction n) :
    ¬ IsTriangleArea n ∧ Module.rank ℤ (congruentCurve n).Point = 0 := by
  obtain ⟨hs,hc,_⟩ := obstruction_data h
  exact ⟨TunnellUpper.no_triangle_of_mismatch hs hc,TunnellUpper.rank_zero_of_mismatch hs hc⟩

theorem no_area_of_core {n : ℕ} (h : Obstruction (TunnellDecision.kernel n)) :
    ¬ IsTriangleArea n :=
  fun ha => (no_area h).1 ((TunnellDecision.triangle_kernel n).mpr ha)

theorem unbounded_nonareas (B r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    ∃ n : ℕ, B < n ∧ n % 8 = r ∧ Squarefree n ∧ ¬ IsTriangleArea n ∧
      Module.rank ℤ (congruentCurve n).Point = 0 := by
  obtain ⟨n,hb,hm,h,hs,_⟩ := unbounded_obstruction B r hr
  exact ⟨n,hb,hm,hs,no_area h⟩

/-- The residue class alone cannot decide any of the three nonautomatic cases. -/
theorem mixed_in_class (B r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    ∃ a b : ℕ, B < a ∧ a < b ∧ a % 8 = r ∧ b % 8 = r ∧ Squarefree a ∧ Squarefree b ∧
      TunnellCounts a ∧ ¬ TunnellCounts b ∧ IsTriangleArea a ∧ ¬ IsTriangleArea b ∧
      (TunnellFamily.hypotenuses a).Infinite := by
  obtain ⟨a,hba,_,ha,hsa,hca,hi⟩ := TunnellFamily.unbounded_counted B 1 r
    (by decide) squarefree_one (by omega) (by omega)
  obtain ⟨b,hab,hb,h,hb',hcb,_⟩ := unbounded_obstruction a r hr
  exact ⟨a,b,hba,hab,ha,hb,hsa,hb',hca,hcb,
    (TunnellFamily.triangle_iff_infinitely_many hsa.ne_zero).mpr hi,(no_area h).1,hi⟩

end TunnellPrime

#print axioms TunnellPrime.no_area
#print axioms TunnellPrime.no_area_of_core
#print axioms TunnellPrime.unbounded_nonareas
#print axioms TunnellPrime.mixed_in_class
