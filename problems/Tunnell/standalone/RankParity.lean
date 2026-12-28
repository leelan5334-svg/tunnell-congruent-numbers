import standalone.ParityConsequences
import standalone.TunnellIff
import OAI.NumberTheory.BSD.RADCOM

/- Lift the unconditional analytic sign and order formulas to algebraic
   rank. The two original Tunnell statements do not import this module. -/

namespace TunnellParity
open Conjectures.MathEncyclopedia.TunnellConverseOdd

private theorem rank_equality : RationalRankEquality := by
  intro E hE L hL
  exact (OAI.NumberTheory.BSD.RADCOM.main E hE).2 L hL

theorem rank_profile {n : ℕ} (hs : Squarefree n) :
    ∃ k : ℕ, Module.rank ℤ (congruentCurve n).Point = (k:Cardinal) ∧
      (Odd k ↔ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) ∧
      (TunnellCounts n ↔ 0 < k) :=
  rank_profile_of_equality rank_equality hs

theorem counts_iff_rank_two {n : ℕ} (hs : Squarefree n)
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    TunnellCounts n ↔ (2:Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point :=
  counts_iff_rank_two_of_equality rank_equality hs hn

theorem triangle_iff_rank_two {n : ℕ} (hs : Squarefree n)
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    IsTriangleArea n ↔ (2:Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point :=
  (counts_iff_triangle hs).symm.trans (counts_iff_rank_two hs hn)

end TunnellParity

#print axioms TunnellParity.rank_profile
#print axioms TunnellParity.counts_iff_rank_two
#print axioms TunnellParity.triangle_iff_rank_two
