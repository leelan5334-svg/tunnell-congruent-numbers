import Mathlib

/- Original statement expressions. No project, solver or BSD imports. -/

def TunnellFrozenBaseline.oddGoal : Prop := (by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Odd n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 2*x^2+1*y^2+t*z^2}
     2 * T 32 = T 8 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b)

def TunnellFrozenBaseline.evenGoal : Prop := (by
  classical
  exact
    ∀ n : ℕ, Squarefree n → Even n →
     let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 8*x^2+2*y^2+t*z^2}
     2 * T 64 = T 16 → ∃ a b c : ℚ, a^2+b^2=c^2 ∧ (n : ℚ) = (2⁻¹ : ℚ)*a*b)
