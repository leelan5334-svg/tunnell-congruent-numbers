import audit.FrozenBaseline
import standalone.TunnellBoth

/- The expected types were elaborated in the separate Mathlib-only module. -/

theorem TunnellElaboratedTargets.odd : TunnellFrozenBaseline.oddGoal :=
  Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem TunnellElaboratedTargets.even : TunnellFrozenBaseline.evenGoal :=
  Conjectures.MathEncyclopedia.TunnellConverseEven

#print axioms TunnellElaboratedTargets.odd
#print axioms TunnellElaboratedTargets.even
