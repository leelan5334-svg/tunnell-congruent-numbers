import standalone.ShortModel
import OAI.NumberTheory.BSD.RADCOM.Join.Part24

/- This application uses the upstream short-model theorem directly.
   The original template statements remain in TunnellBoth. -/

namespace TunnellShortModel

open Conjectures.MathEncyclopedia.TunnellConverseOdd

theorem original_goals : OddGoal ∧ EvenGoal :=
  both_goals OAI.NumberTheory.BSD.RADCOM.Join.LowerShort

theorem independent_pair {n : ℕ} (hs : Squarefree n)
    (hn : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) (hc : TunnellCounts n) :
    ∃ P : Fin 2 → (congruentCurve n).Point, LinearIndependent ℤ P :=
  two_points OAI.NumberTheory.BSD.RADCOM.Join.LowerShort hs hn hc

end TunnellShortModel

#print axioms TunnellShortModel.original_goals
#print axioms TunnellShortModel.independent_pair
