import audit.TableTenThousand

private def fraction (q : ℚ) := s!"{q.num}/{q.den}"

/- Exercise the actual compiled function on every covered argument and
   both boundaries. The mathematical proof does not use this output. -/
def main : IO Unit := do
  for n in [:10002] do
    match TunnellTable.lookup n with
    | none => IO.println s!"{n}\t-\t-\t-"
    | some (a,b,c) => IO.println s!"{n}\t{fraction a}\t{fraction b}\t{fraction c}"
