import Conjectures.MathEncyclopedia.TunnellConverseOdd.CentralPositivity

open Conjectures.MathEncyclopedia.TunnellConverseOdd

/- Check the coefficients with the two ternary forms literally written out.
   This file does not use the external proof of a rank bound. -/
theorem rawOddValue {n : ℕ} (hs : Squarefree n) (ho : Odd n)
    {L L₁ : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L)
    (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 2*x^2+1*y^2+t*z^2}
    4 * (Real.sqrt n:ℂ) * L 1 = (2*(T 32:ℂ) - T 8)^2 * L₁ 1 := by
  dsimp only
  have h := hL.central_value_odd hs ho h₁
  unfold tunnellOddDiff tunnellOddSet at h
  push_cast at h
  exact h

theorem rawEvenValue {n : ℕ} (hs : Squarefree n) (he : Even n)
    {L L₁ : ℂ → ℂ} (hL : CurveAnalytic (congruentCurve n) L)
    (h₁ : CurveAnalytic (congruentCurve 1) L₁) :
    let T := fun t : ℤ => Set.ncard {(x,y,z) : ℤ × ℤ × ℤ | (n : ℤ) = 8*x^2+2*y^2+t*z^2}
    2 * (Real.sqrt n:ℂ) * L 1 = (2*(T 64:ℂ) - T 16)^2 * L₁ 1 := by
  dsimp only
  have h := hL.central_value_even hs he h₁
  unfold tunnellEvenDiff tunnellEvenSet at h
  push_cast at h
  exact h

#print axioms rawOddValue
#print axioms rawEvenValue
#print axioms discGauss_exact
#print axioms CurveAnalytic.positive_iff
#print axioms tunnell_value_formula
