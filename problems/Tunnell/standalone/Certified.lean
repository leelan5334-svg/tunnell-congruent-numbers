import standalone.TunnellIff
import standalone.Witness

/- The decision test rules out failed searches. On a positive answer we
   use the existence proof to justify termination of an exhaustive search.
   No a priori bound on the height, or practical runtime, is asserted. -/

open Conjectures.MathEncyclopedia.TunnellConverseOdd TunnellDecision

namespace TunnellWitness

def solve (n : ℕ) : Option Sides :=
  if h : isCongruent n = true then
    some (findSides n ((decision_iff n).mp h).1 ((decision_iff n).mp h).2)
  else none

theorem solve_spec (n : ℕ) :
    match solve n with
    | some t => Correct n t
    | none => ¬ (0 < n ∧ IsTriangleArea n) := by
  by_cases h : isCongruent n = true
  · simp only [solve,h,↓reduceDIte]
    exact findSides_correct _ _ _
  · simp only [solve,h]
    exact fun he => h ((decision_iff n).mpr he)

theorem solve_isSome (n : ℕ) :
    (solve n).isSome = true ↔ 0 < n ∧ IsTriangleArea n := by
  rw [← decision_iff]
  unfold solve
  split <;> simp_all

end TunnellWitness

#print axioms TunnellWitness.solve_spec
#print axioms TunnellWitness.solve_isSome
