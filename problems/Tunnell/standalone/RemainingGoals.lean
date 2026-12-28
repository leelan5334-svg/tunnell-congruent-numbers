import standalone.IntegerDescent
import standalone.PositiveCounts
import audit.FiniteTenThousand

/- The two residual statements are explicit goals, not assumptions hidden in
   a theorem claiming either original result. No external rank input. -/
namespace TunnellDescent

open Conjectures.MathEncyclopedia.TunnellConverseOdd
open TunnellPositive

def AutomaticTail : Prop :=
  ∀ n : ℕ, 10000 < n → Squarefree n →
    (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → Split n

def BalancedTail : Prop :=
  ∀ n : ℕ, 10000 < n → Squarefree n →
    (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) →
    (evenZ n).Nonempty → (oddZ n).Nonempty →
    (evenZ n).ncard = (oddZ n).ncard → Split n

theorem split_bounded {n : ℕ} (hle : n ≤ 10000) (hs : Squarefree n)
    (hc : TunnellCounts n) : Split n := by
  apply (split_iff hs).mp
  by_cases h : Odd n
  · exact TunnellFinite.bounded_odd n hle hs h ((tunnellCounts_odd h).mp hc)
  · have he := Nat.not_odd_iff_even.mp h
    exact TunnellFinite.bounded_even n hle hs he ((tunnellCounts_even he).mp hc)

theorem tail_iff :
    (∀ n : ℕ, Squarefree n → TunnellCounts n → Split n) ↔
    AutomaticTail ∧ BalancedTail := by
  constructor
  · intro h
    constructor
    · intro n _ hs hr
      exact h n hs (tunnellCounts_automatic hr)
    · intro n _ hs _ _ _ hb
      exact h n hs ((counts_iff_balance n).mpr hb)
  · rintro ⟨ha,hb⟩ n hs hc
    rcases le_or_gt n 10000 with hn|hn
    · exact split_bounded hn hs hc
    rcases (split_counts hs).mp hc with ⟨hr,_⟩ | ⟨hr,he,ho,hbal⟩
    · exact ha n hn hs hr
    · exact hb n hn hs hr he ho hbal

/-- Exact equivalence, including the entire unbounded range. -/
theorem original_iff_tails :
    (OddStatement ∧ EvenStatement) ↔ AutomaticTail ∧ BalancedTail := by
  rw [odd_iff, even_iff, ← tail_iff]
  constructor
  · rintro ⟨ha,hb⟩ n hs hc
    by_cases h : Odd n
    · exact ha n hs h ((tunnellCounts_odd h).mp hc)
    · have he := Nat.not_odd_iff_even.mp h
      exact hb n hs he ((tunnellCounts_even he).mp hc)
  · intro h
    constructor
    · intro n hs ho T ht
      exact h n hs ((tunnellCounts_odd ho).mpr ht)
    · intro n hs he T ht
      exact h n hs ((tunnellCounts_even he).mpr ht)

end TunnellDescent

#print axioms TunnellDescent.split_bounded
#print axioms TunnellDescent.tail_iff
#print axioms TunnellDescent.original_iff_tails
