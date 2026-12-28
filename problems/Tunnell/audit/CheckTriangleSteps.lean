import audit.TriangleSteps
import audit.TableTenThousand

/- Compare actual outputs of the Lean recurrence with Python. This test uses
   the finite table for inputs. TriangleSteps.lean itself only uses Mathlib. -/

private def emit (tag : String) (t : TriangleSteps.Sides) : IO Unit := do
  let (a,b,c) := t
  IO.println s!"{tag}\t{a.num}/{a.den}\t{b.num}/{b.den}\t{c.num}/{c.den}"

def main : IO Unit := do
  for n in [1:10001] do
    if let some triangle := TunnellTable.lookup n then
      emit (toString n) (TriangleSteps.advance triangle)
  for k in ([(1 : ℚ),1/2,1/7,3/4] : List ℚ) do
    for i in [1:4] do
      emit s!"{k.num}/{k.den}#{i}" (TriangleSteps.orbit (4*k,3*k,5*k) i)
