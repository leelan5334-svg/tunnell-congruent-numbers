import standalone.Decision

open TunnellDecision

private def row (n : ℕ) : IO Unit := do
  let m := kernel n
  let (a,b,t) : ℕ × ℕ × ℕ := if m % 2 = 1 then (2,1,32) else (8,2,64)
  let first := count m a b t
  let second := count m a b (t / 4)
  let testResult := isCongruent n
  IO.println s!"{n}\t{scale n}\t{m}\t{t}\t{first}\t{t/4}\t{second}\t{testResult}"

def main (args : List String) : IO Unit := do
  IO.println "n\tscale\tsquarefree_part\tt1\tT1\tt2\tT2\tpositive_and_equal"
  match args with
  | ["--through", last] =>
    let some bound := last.toNat? | throw <| IO.userError "Use a natural number"
    for n in [:bound+1] do row n
  | _ =>
    for s in args do
      let some n := s.toNat? | throw <| IO.userError "Use a natural number"
      row n
