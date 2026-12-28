import standalone.Witness

open TunnellWitness

private def fraction (x : ℚ) : String := s!"{x.num}/{x.den}"

def main (args : List String) : IO Unit := do
  let bound :: inputs := args | throw <| IO.userError "Expected a bound and natural numbers"
  let some limit := bound.toNat? | throw <| IO.userError "Invalid height bound"
  IO.println "n\tlimit\tresult\ta\tb\tc"
  for raw in inputs do
    let some n := raw.toNat? | throw <| IO.userError "Use a natural number"
    match bounded n limit with
    | none =>
        let state := if n == 0 then "excluded-zero" else "no-hit-in-range"
        IO.println s!"{n}\t{limit}\t{state}\t-\t-\t-"
    | some (a,b,c) =>
        IO.println s!"{n}\t{limit}\tfound\t{fraction a}\t{fraction b}\t{fraction c}"
