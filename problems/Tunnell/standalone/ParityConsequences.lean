import standalone.ParityAnalytic
import standalone.ParityFinite

/- Unconditional conclusions on analytic orders, and their consequences
   under explicit rank hypotheses. The rank arguments are separate. -/
namespace TunnellParity

open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem order_profile {n : ℕ} (hs : Squarefree n) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) :
    ∃ k : ℕ, analyticOrderAt L 1 = (k:ℕ∞) ∧
      (Odd k ↔ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) ∧
      (TunnellCounts n ↔ 0 < k) := by
  obtain ⟨k,hk⟩ := finite_order hs hL
  refine ⟨k,hk,order_parity hs hL hk,?_⟩
  rw [counts_iff_positive_order hs hL,hk]
  change (1:ℕ∞) ≤ (k:ℕ∞) ↔ 1 ≤ k
  norm_cast

theorem counts_iff_order_two {n : ℕ} (hs : Squarefree n)
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) {L : ℂ → ℂ}
    (hL : CurveAnalytic (congruentCurve n) L) :
    TunnellCounts n ↔ (2:ℕ∞) ≤ analyticOrderAt L 1 := by
  obtain ⟨k,hk,hodd,hc⟩ := order_profile hs hL
  have hnot : ¬ Odd k := fun h => by have := hodd.mp h; omega
  have hpar := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnot)
  rw [hc,hk]
  have h2 : (2:ℕ∞) ≤ (k:ℕ∞) ↔ 2 ≤ k := by norm_cast
  rw [h2]
  omega

theorem rank_two_of_lower (h : RationalRankLower) {n : ℕ} (hs : Squarefree n)
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) (hc : TunnellCounts n) :
    (2:Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point := by
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  have ho := (counts_iff_order_two hs hn hL).mp hc
  have hr := h (congruentCurve n) (congruentCurve_isElliptic hs.ne_zero) L hL 2
    (by simpa using ho)
  simpa using hr

theorem rank_profile_of_equality (h : RationalRankEquality) {n : ℕ} (hs : Squarefree n) :
    ∃ k : ℕ, Module.rank ℤ (congruentCurve n).Point = (k:Cardinal) ∧
      (Odd k ↔ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) ∧
      (TunnellCounts n ↔ 0 < k) := by
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  obtain ⟨k,hk,hr⟩ := h (congruentCurve n) (congruentCurve_isElliptic hs.ne_zero) L hL
  refine ⟨k,hr,order_parity hs hL hk,?_⟩
  rw [counts_iff_positive_order hs hL,hk]
  change (1:ℕ∞) ≤ (k:ℕ∞) ↔ 1 ≤ k
  norm_cast

theorem counts_iff_rank_two_of_equality (h : RationalRankEquality) {n : ℕ}
    (hs : Squarefree n) (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    TunnellCounts n ↔ (2:Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point := by
  obtain ⟨L,hL,_⟩ := curveAnalytic_existsUnique hs
  obtain ⟨k,hk,hr⟩ := h (congruentCurve n) (congruentCurve_isElliptic hs.ne_zero) L hL
  rw [counts_iff_order_two hs hn hL,hk,hr]
  norm_cast

end TunnellParity

#print axioms TunnellParity.order_profile
#print axioms TunnellParity.counts_iff_order_two
#print axioms TunnellParity.rank_two_of_lower
#print axioms TunnellParity.rank_profile_of_equality
#print axioms TunnellParity.counts_iff_rank_two_of_equality
