import Conjectures.MathEncyclopedia.TunnellConverseOdd.CuspCentral
import Conjectures.MathEncyclopedia.TunnellConverseOdd.ConverseReduction

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Unconditional central vanishing from Tunnell's two counting tests.
The rank input to the last implication is kept explicit.
-/

theorem centralZero_of_counts_restricted (n : ℕ) [hn : Fact (IsTunnellN n)]
    (hc : TunnellCounts n) : HasCentralZero n := by
  have hs := hn.out.1
  by_cases he : Even n
  · obtain ⟨m,rfl,hs',ho⟩ := squarefree_even_factor hs he
    let _ : NeZero m := ⟨hs'.ne_zero⟩
    exact (centralZero_iff_even hs' ho).mpr
      (Farey.L_one_zero_of_counts _ (Farey.cmAverage_even hs' ho) hc)
  · let _ : NeZero n := ⟨hs.ne_zero⟩
    have ho := Nat.not_even_iff_odd.mp he
    exact (centralZero_iff_odd hs ho).mpr
      (Farey.L_one_zero_of_counts _ (Farey.cmAverage_odd ho) hc)

theorem grossCentral : GrossCentral := by
  intro n hn k hm hz
  exact centralZero_of_counts_restricted n ((grossZero_iff_counts hm).mp hz)

theorem countsCentral : CountsCentral := grossCentral_iff_countsCentral.mp grossCentral

theorem centralZero_of_odd_counts {n : ℕ} (hs : Squarefree n) (ho : Odd n)
    (hc : 2 * (tunnellOddSet n 32).ncard = (tunnellOddSet n 8).ncard) :
    HasCentralZero n :=
  countsCentral n hs ((tunnellCounts_odd ho).mpr hc)

theorem centralZero_of_even_counts {n : ℕ} (hs : Squarefree n) (he : Even n)
    (hc : 2 * (tunnellEvenSet n 64).ncard = (tunnellEvenSet n 16).ncard) :
    HasCentralZero n :=
  countsCentral n hs ((tunnellCounts_even he).mpr hc)

theorem positive_order_of_counts {n : ℕ} (hs : Squarefree n) (hc : TunnellCounts n)
    {L : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L) :
    (1 : ℕ∞) ≤ analyticOrderAt L 1 :=
  (one_le_analyticOrderAt_iff hL).mpr ((centralZero_iff hL).mp (countsCentral n hs hc))

theorem both_goals_of_rank (hr : CentralRankOne) : OddGoal ∧ EvenGoal :=
  both_goals_of_trace_and_rank grossCentral hr

theorem both_goals_of_lower (hr : RationalRankLower) : OddGoal ∧ EvenGoal :=
  both_goals_of_rank (centralRankOne_of_lower hr)

theorem both_goals_of_rank_equality (hr : RationalRankEquality) : OddGoal ∧ EvenGoal :=
  both_goals_of_lower (rankLower_of_equality hr)

end Conjectures.MathEncyclopedia.TunnellConverseOdd
