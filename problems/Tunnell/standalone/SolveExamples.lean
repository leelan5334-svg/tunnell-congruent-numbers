import standalone.Certified

open TunnellWitness

private def fraction (q : ℚ) := s!"{q.num}/{q.den}"

/- Small examples of the total search. The input set is deliberately small
   since the first successful pair can have very high height. -/
def main : IO Unit := do
  IO.println "n\tresult\ta\tb\tc"
  for n in [0,1,2,3,5,6,7,10,14,15,20,21,22,24,30,34,41,65,136,138,145,154,161] do
    match solve n with
    | none => IO.println s!"{n}\tno\t-\t-\t-"
    | some (a,b,c) => IO.println s!"{n}\tyes\t{fraction a}\t{fraction b}\t{fraction c}"
