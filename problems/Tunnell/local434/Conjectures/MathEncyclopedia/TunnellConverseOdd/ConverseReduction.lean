import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralValue

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
The exact frozen propositions, and the remaining rank input. The assembly
theorems below take explicit mathematical hypotheses. They are not proofs
of either frozen proposition on their own.
-/

/-- Frozen odd proposition from the local prepare template. -/
def OddGoal : Prop := by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Odd n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 2*x^2+1*y^2+t*z^2}
     2 * T 32 = T 8 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b

/-- Frozen even proposition from the local prepare template. -/
def EvenGoal : Prop := by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Even n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 8*x^2+2*y^2+t*z^2}
     2 * T 64 = T 16 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b

/-- The only rank inequality needed in this argument. -/
def CentralRankOne : Prop :=
  ∀ (n : ℕ), Squarefree n → ∀ (L : ℂ → ℂ), CurveAnalytic (congruentCurve n) L →
    (1 : ℕ∞) ≤ analyticOrderAt L 1 → (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point

/-- Shape of the general lower bound on analytic orders over the rationals. -/
def RationalRankLower : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ), E.IsElliptic → ∀ L : ℂ → ℂ, CurveAnalytic E L →
    ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ Module.rank ℤ E.Point

/-- Shape of the natural-valued analytic and algebraic rank equality. -/
def RationalRankEquality : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ), E.IsElliptic → ∀ L : ℂ → ℂ, CurveAnalytic E L →
    ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ Module.rank ℤ E.Point = (a : Cardinal)

lemma rankLower_of_equality (h : RationalRankEquality) : RationalRankLower := by
  intro E hE L hL m hm
  obtain ⟨a,ha,hr⟩ := h E hE L hL
  rw [ha] at hm
  rw [hr]
  have hma : m ≤ a := by exact_mod_cast hm
  exact_mod_cast hma

lemma centralRankOne_of_lower (h : RationalRankLower) : CentralRankOne := by
  intro n hs L hL h₁
  have hr := h (congruentCurve n) (congruentCurve_isElliptic hs.ne_zero) L hL 1
  simpa only [Nat.cast_one] using hr (by simpa only [Nat.cast_one] using h₁)

lemma one_le_analyticOrderAt_iff {E : WeierstrassCurve.Affine ℚ} {L : ℂ → ℂ}
    (hL : CurveAnalytic E L) : (1 : ℕ∞) ≤ analyticOrderAt L 1 ↔ L 1 = 0 := by
  rw [Order.one_le_iff_ne_zero,(hL.1.analyticAt 1).analyticOrderAt_ne_zero]

lemma centralRankOne_iff :
    CentralRankOne ↔ ∀ n : ℕ, Squarefree n → HasCentralZero n →
      (1 : Cardinal) ≤ Module.rank ℤ (congruentCurve n).Point := by
  constructor
  · rintro h n hs ⟨L,hL,hz⟩
    exact h n hs L hL ((one_le_analyticOrderAt_iff hL).mpr hz)
  · intro h n hs L hL ho
    exact h n hs ⟨L,hL,(one_le_analyticOrderAt_iff hL).mp ho⟩

def IsTriangleArea (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ (n : ℚ) = (2⁻¹ : ℚ) * a * b

theorem triangle_of_centralZero (hr : CentralRankOne) {n : ℕ} (hs : Squarefree n)
    (hz : HasCentralZero n) : IsTriangleArea n :=
  exists_triangle_of_one_le_rank (centralRankOne_iff.mp hr n hs hz)

theorem triangle_automatic_of_rank (hr : CentralRankOne) {n : ℕ} (hs : Squarefree n)
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : IsTriangleArea n :=
  triangle_of_centralZero hr hs (centralZero_automatic hs h)

theorem both_goals_iff :
    (OddGoal ∧ EvenGoal) ↔ ∀ n : ℕ, Squarefree n → TunnellCounts n → IsTriangleArea n := by
  constructor
  · rintro ⟨ho,he⟩ n hs hc
    by_cases h : Even n
    · exact he n hs h ((tunnellCounts_even h).mp hc)
    · have hodd := Nat.not_even_iff_odd.mp h
      exact ho n hs hodd ((tunnellCounts_odd hodd).mp hc)
  · intro h
    constructor
    · intro n hs ho T ht
      exact h n hs ((tunnellCounts_odd ho).mpr ht)
    · intro n hs he T ht
      exact h n hs ((tunnellCounts_even he).mpr ht)

/-- Explicit conditional assembly for both targets. -/
theorem both_goals_of_trace_and_rank (hc : GrossCentral) (hr : CentralRankOne) : OddGoal ∧ EvenGoal :=
  both_goals_iff.mpr fun n hs h =>
    triangle_of_centralZero hr hs (grossCentral_iff_countsCentral.mp hc n hs h)

theorem odd_goal_of_trace_and_rank (hc : GrossCentral) (hr : CentralRankOne) : OddGoal :=
  (both_goals_of_trace_and_rank hc hr).1

theorem even_goal_of_trace_and_rank (hc : GrossCentral) (hr : CentralRankOne) : EvenGoal :=
  (both_goals_of_trace_and_rank hc hr).2

end Conjectures.MathEncyclopedia.TunnellConverseOdd
