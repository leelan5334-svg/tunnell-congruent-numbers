import Mathlib
import Conjectures.MathEncyclopedia.TunnellConverseOdd.CountsCentral
import OAI.NumberTheory.BSD.RADCOM

/- Local Lean 4.34.1 only. The two propositions are copied from the original
   Goldbach templates. This file relies on the separate OpenAI BSD proof. -/

theorem Conjectures.MathEncyclopedia.TunnellConverseOdd : (by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Odd n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 2*x^2+1*y^2+t*z^2}
     2 * T 32 = T 8 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b) := by
  exact (Conjectures.MathEncyclopedia.TunnellConverseOdd.both_goals_of_lower OAI.NumberTheory.BSD.RADCOM.lower).1

theorem Conjectures.MathEncyclopedia.TunnellConverseEven : (by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Even n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 8*x^2+2*y^2+t*z^2}
     2 * T 64 = T 16 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b) := by
  exact (Conjectures.MathEncyclopedia.TunnellConverseOdd.both_goals_of_lower OAI.NumberTheory.BSD.RADCOM.lower).2

#print axioms Conjectures.MathEncyclopedia.TunnellConverseOdd
#print axioms Conjectures.MathEncyclopedia.TunnellConverseEven
