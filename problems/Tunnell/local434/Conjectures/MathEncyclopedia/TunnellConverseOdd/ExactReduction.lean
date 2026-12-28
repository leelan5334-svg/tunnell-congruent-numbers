import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralCriterion
import Conjectures.MathEncyclopedia.TunnellConverseOdd.TriangleRank

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
This gives the converse reduction too. Only the rank bound for the
congruent number family at order at least one is involved. Nothing in
this argument recovers BSD for arbitrary elliptic curves.
-/

theorem triangle_iff_positive_rank {n : ℕ} (hn : n ≠ 0) :
    IsTriangleArea n ↔ (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point := by
  refine ⟨?_,exists_triangle_of_one_le_rank⟩
  rintro ⟨a,b,c,htri,harea⟩
  exact one_le_rank_of_triangle hn htri harea

theorem centralRankOne_of_both_goals (h : OddGoal ∧ EvenGoal) : CentralRankOne := by
  rw [centralRankOne_iff]
  intro n hs hz
  exact (triangle_iff_positive_rank hs.ne_zero).mp
    (both_goals_iff.mp h n hs (counts_of_centralZero hs hz))

theorem both_goals_iff_centralRankOne : (OddGoal ∧ EvenGoal) ↔ CentralRankOne :=
  ⟨centralRankOne_of_both_goals,both_goals_of_rank⟩

/-- Rank positivity at a central zero, with the parity fixed in advance. -/
def CentralRankOn (p : ℕ → Prop) : Prop :=
  ∀ n : ℕ, Squarefree n → p n → HasCentralZero n →
    (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point

theorem oddGoal_iff_rank : OddGoal ↔ CentralRankOn Odd := by
  constructor
  · intro h n hs ho hz
    exact (triangle_iff_positive_rank hs.ne_zero).mp
      (h n hs ho ((tunnellCounts_odd ho).mp (counts_of_centralZero hs hz)))
  · intro h n hs ho T ht
    exact exists_triangle_of_one_le_rank
      (h n hs ho (centralZero_of_odd_counts hs ho ht))

theorem evenGoal_iff_rank : EvenGoal ↔ CentralRankOn Even := by
  constructor
  · intro h n hs he hz
    exact (triangle_iff_positive_rank hs.ne_zero).mp
      (h n hs he ((tunnellCounts_even he).mp (counts_of_centralZero hs hz)))
  · intro h n hs he T ht
    exact exists_triangle_of_one_le_rank
      (h n hs he (centralZero_of_even_counts hs he ht))

end Conjectures.MathEncyclopedia.TunnellConverseOdd
