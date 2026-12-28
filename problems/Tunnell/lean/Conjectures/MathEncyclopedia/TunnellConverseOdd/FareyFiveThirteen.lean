import Conjectures.MathEncyclopedia.TunnellConverseOdd.FareyTable

namespace Conjectures.MathEncyclopedia.TunnellConverseOdd

/-!
Explicit paths for the 6 and 14 branches. All incidences, determinants,
interior relations, endpoint sums and table entries are kernel checked.
-/

namespace Farey

private def fan5 : Fan 5
  | none => ⟨1,5,[]⟩
  | some j => match j.val with
    | 0 => ⟨5,1,[]⟩
    | 1 => ⟨5,5,[(5,1,1)]⟩
    | 2 => ⟨5,5,[(3,2,1),(2,1,3)]⟩
    | 3 => ⟨5,5,[(2,3,1),(3,1,2)]⟩
    | _ => ⟨5,5,[(2,4,1),(2,3,2),(2,2,3),(2,1,4)]⟩

private theorem fan5_valid : ∀ j, Route.valid j (fan5 j) = true := by
  decide +kernel

private theorem fan5_balanced : Balanced fan5 2 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem fan5_table :
    ∀ i : Fin 32, rowValue fan5 2 i.val 1 = 32 * period32 i.val := by
  decide +kernel

theorem candidate5 : Models32 (periodCandidate 5) :=
  candidate_of_table (by decide) (by decide) fan5_valid fan5_balanced fan5_table

private def fan13 : Fan 13
  | none => ⟨1,13,[]⟩
  | some j => match j.val with
    | 0 => ⟨13,1,[]⟩
    | 1 => ⟨13,13,[(13,1,1)]⟩
    | 2 => ⟨13,13,[(7,2,1),(2,1,7)]⟩
    | 3 => ⟨13,13,[(5,3,1),(2,2,5),(2,1,9)]⟩
    | 4 => ⟨13,13,[(4,4,1),(2,3,4),(2,2,7),(2,1,10)]⟩
    | 5 => ⟨13,13,[(3,5,1),(3,2,3),(2,1,8)]⟩
    | 6 => ⟨13,13,[(3,6,1),(2,5,3),(2,4,5),(2,3,7),(2,2,9),(2,1,11)]⟩
    | 7 => ⟨13,13,[(2,7,1),(7,1,2)]⟩
    | 8 => ⟨13,13,[(2,8,1),(3,3,2),(3,1,5)]⟩
    | 9 => ⟨13,13,[(2,9,1),(2,5,2),(5,1,3)]⟩
    | 10 => ⟨13,13,[(2,10,1),(2,7,2),(2,4,3),(4,1,4)]⟩
    | 11 => ⟨13,13,[(2,11,1),(2,9,2),(2,7,3),(2,5,4),(2,3,5),(3,1,6)]⟩
    | _ => ⟨13,13,[(2,12,1),(2,11,2),(2,10,3),(2,9,4),(2,8,5),(2,7,6),(2,6,7),(2,5,8),(2,4,9),(2,3,10),(2,2,11),(2,1,12)]⟩

private theorem fan13_valid : ∀ j, Route.valid j (fan13 j) = true := by
  decide +kernel

private theorem fan13_balanced : Balanced fan13 6 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem fan13_table :
    ∀ i : Fin 32, rowValue fan13 6 i.val 1 = 32 * period32 i.val := by
  decide +kernel

theorem candidate13 : Models32 (periodCandidate 13) :=
  candidate_of_table (by decide) (by decide) fan13_valid fan13_balanced fan13_table

/-- The two projections agree pointwise, before any character average. -/
theorem five_eq_thirteen : periodCandidate 5 = periodCandidate 13 :=
  candidate5.unique candidate13

end Farey

end Conjectures.MathEncyclopedia.TunnellConverseOdd
