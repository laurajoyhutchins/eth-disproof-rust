"""Generate a Lean coefficient replay from the exact 40-case JSON export.

Run the generator after gir_coeff_audit_v2.py, then execute the generated
Lean file against the pinned #536 source closure. This driver is a
candidate until the actual Lean replay has passed.
"""
import hashlib
import json
import pathlib
import sys

EXPECTED_SHA = "8a9420ccaefa211065e3e48656fbb4b3d94642af793c0eecde138818e119b6a8"

HEADER = r"""
import GirGeographicCount

open GIR.Counting GIR.Embedding GIR.RobustRetrieval

set_option maxRecDepth 4096
set_option maxHeartbeats 0

structure Expected where
  eta : Hints
  reference : Poly
  axes : List Poly
  owned : Poly

def samePoly (p q : Poly) : Bool :=
  p.length == q.length && p.all (fun x => q.contains x) &&
    q.all (fun x => p.contains x)

def fullHint (p : Prepared) (x : Nat → Bool) : Hints :=
  p.blocks.map fun b => hintVector p.keys b x (fun _ => true)

def directPoly (p : Prepared) (eta : Hints) : Poly :=
  let u := 2*p.placement.k
  (words p.placement.variables.length).foldl (fun acc bits =>
    let x := fun j => bits[j]!
    if fullHint p x != eta then acc else
    let rows := (List.range p.placement.predicates.length).map fun row =>
      let ins := p.incidences.filter (fun i => i.edge.1 == row)
      let factors := ins.map fun i =>
        let l := add (linearPart p eta 0 false i x)
                     (linearPart p eta 0 true i x)
        if i.positive then add (scalar u 1) (neg l) else l
      add (scalar u 1) (neg (product u factors))
    add acc (product u rows)) []

def axisPoly (p : Prepared) (eta : Hints) (axis cap : Nat) : Poly :=
  -- Outside 0 <= gamma <= eta, the actual localChecks reject the split.
  -- Enumerate feasible component ranges only, just as in the Python audit.
  let domains := eta.flatten.map fun v => (List.range (v.toNat+1)).map Int.ofNat
  foldChoices (fun flat acc =>
    let gamma := unpack p.keys.length p.blocks.length flat
    foldMasks (fun mask acc =>
      let selected := p.incidences.zip mask
      let z := product (2*p.placement.k)
        ((List.range p.placement.g).map fun color =>
          clusterSum p eta gamma axis color selected)
      add acc z) p.incidences.length cap [] acc) domains [] []

def checkCase (id : Nat) (p : Placement) (f : Formula) (d cap : Nat)
    (expect : List Expected) (want : Nat) : IO Unit := do
  let rows := f.map (List.map Prod.fst)
  let n := p.variables.length
  let prep := prepare p d f
  if !validGraph n rows || !placementOK n rows p || !supportOK prep cap then
    throw (IO.userError s!"case {id}: structural gate failed")
  for bits in words n do
    let x := fun j => bits[j]!
    let eta := fullHint prep x
    if !expect.any (fun e => e.eta == eta) then
      throw (IO.userError s!"case {id}: missing attainable advice")
    for i in prep.incidences do
      let l := add (linearPart prep eta 0 false i x)
                   (linearPart prep eta 0 true i x)
      if (l.map Prod.snd).sum != (if x i.edge.2 then 1 else 0) then
        throw (IO.userError s!"case {id}: decoder mismatch")
  let mut total : Int := 0
  let mut directTotal : Int := 0
  for e in expect do
    let ref := directPoly prep e.eta
    if !samePoly ref e.reference then
      throw (IO.userError s!"case {id}: direct polynomial mismatch at {repr e.eta}")
    let mut owned : Poly := []
    for axis in List.range (2*p.k) do
      let got := axisPoly prep e.eta axis cap
      if !samePoly got e.axes[axis]! then
        throw (IO.userError s!"case {id}: axis {axis} mismatch at {repr e.eta}")
      owned := add owned (got.filter fun (v,_) => owner cap v == some axis)
    if !samePoly owned e.owned || !samePoly owned ref then
      throw (IO.userError s!"case {id}: ownership mismatch")
    total := total + (owned.map Prod.snd).sum
    directTotal := directTotal + (ref.map Prod.snd).sum
  if total != (want : Int) || directTotal != (want : Int) || oracle n f != want then
    throw (IO.userError s!"case {id}: end-to-end count mismatch")
  IO.println s!"case {id}: coefficient replay passed"
"""

def ln(x):
    if isinstance(x, bool):
        return str(x).lower()
    if isinstance(x, list):
        return "[" + ",".join(map(ln, x)) + "]"
    if isinstance(x, tuple):
        return "(" + ",".join(map(ln, x)) + ")"
    return str(x) if x >= 0 else "(" + str(x) + ")"

def poly(p):
    return ln([(e, v) for e, v in p])

def render(c, i):
    xs, ys, edges = c["xs"], c["ys"], c["edges"]
    slots = []
    for row, var, sign, block, raw_mask in edges:
        mask = [bool(v) for v in raw_mask]
        slots.append(f"⟨({row},{var}),{block},swap {ln(mask)} {ln(xs[var])} {ln(ys[row])},{ln(mask)}⟩")
    placement = f"⟨2,{c['k']},{ln(xs)},{ln(ys)},[{','.join(slots)}]⟩"
    formula = [[(v, bool(s)) for r,v,s,_,_ in edges if r==row] for row in range(len(ys))]
    expected = []
    for e in c["expected"]:
        axes = "[" + ",".join(poly(p) for p in e["axes"]) + "]"
        expected.append(f"⟨{ln(e['eta'])},{poly(e['reference'])},{axes},{poly(e['owned'])}⟩")
    return (f"def p{i} : Placement := {placement}\n"
            f"def f{i} : Formula := {ln(formula)}\n"
            f"def e{i} : List Expected := [\n" + ",\n".join(expected) + "]\n"
            f"#eval checkCase {i} p{i} f{i} {c['d']} {c['cap']} e{i} {c['oracle']}\n")

def main():
    raw = pathlib.Path(sys.argv[1]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != EXPECTED_SHA:
        raise SystemExit("case export hash mismatch")
    cases = json.loads(raw)
    if len(cases) != 40:
        raise SystemExit("unexpected fixture count")
    pathlib.Path(sys.argv[2]).write_text(HEADER + "\n".join(render(c,i) for i,c in enumerate(cases)))

if __name__ == "__main__":
    main()
