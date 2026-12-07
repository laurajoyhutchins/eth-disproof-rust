import GirReduction

/-! Focused executable differential and refusal checks for geographic counting. -/
open GIR.Counting GIR.Embedding GIR.Reduction

def samples : List (Nat × Formula) :=
  [(0,[]),(0,[[]]),(4,[]),(4,[[(1,true),(3,false)]]),
    (2,[[(0,true),(1,true)]]),(2,[[(0,true)],[(1,false)]]),
    (2,[[(0,true),(1,true)],[(0,false),(1,false)]]),
    (1,[[(0,true)],[(0,false)]])]

def runChecks : IO Unit := do
  for (n,f) in samples do
    let want := oracle n f
    let cap := (f.flatten.length+1)/2
    let got := countRun 2 1 0 cap n f
    if got != some want then throw (IO.userError s!"{n} {repr f}: {got} != {want}")
  IO.println s!"{samples.length} bounded-degree differential cases passed"
  let f : Formula := [[(0,true),(1,true)],[(0,false)]]
  let r := reduce 4 f
  if !validGraph r.n (r.formula.map (List.map Prod.fst)) then
    throw (IO.userError "invalid reduced graph")
  if count3Run 2 1 0 2 4 f != some (oracle 4 f) then
    throw (IO.userError "reduction failed")
  IO.println "occurrence reduction and unused-variable multiplier passed"
  -- This hand-placed copy exercises an actual nonzero geographically
  -- remote coefficient; the small k=1 complement-only fixture cannot.
  let s := [false,false,true,true]
  let t := [false,true,false,true]
  let labels : Pair := ([0,0,0,0],[1,1,1,1])
  let x := swap s labels.1 labels.2
  let y := swap t labels.1 labels.2
  let p : Placement := ⟨2,2,[x.1,y.1],[x.2,y.2],
    [⟨(0,0),0,labels,s⟩,⟨(1,1),0,labels,t⟩]⟩
  let f : Formula := [[(0,true)],[(1,false)]]
  let q := prepare p 0 f
  if !placementOK 2 [[0],[1]] p || !supportOK q 1 then
    throw (IO.userError "remote fixture failed admission")
  if !(q.incidences.any fun i => i.terms.any fun t => t.degree.sum > 0) then
    throw (IO.userError "remote decoder branch was not exercised")
  if countPrepared q 1 != (oracle 2 f : Int) then
    throw (IO.userError "remote fixture count failed")
  IO.println "nonzero remote coefficient and restricted marker ownership passed"
  if countRun 2 1 1 3 2 [[(0,true)]] != none then throw (IO.userError "bad d accepted")
  if countRun 2 1 0 3 1 [[(1,true)]] != none then throw (IO.userError "bad index accepted")
  IO.println "invalid-parameter and invalid-index refusals passed"

#eval runChecks
