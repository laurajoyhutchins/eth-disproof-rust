import GirLinear

/-! Section 4 geographic counting. Each axis retains only low-degree
    incidence selections, contracts independent clusters, and owns a
    monomial iff it is its first low-degree axis. All arithmetic is exact. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

abbrev Literal := Nat × Bool
abbrev Formula := List (List Literal)
abbrev Exponent := List Nat
abbrev Poly := List (Exponent × Int)

def insertTerm (e : Exponent) (c : Int) : Poly → Poly
  | [] => if c == 0 then [] else [(e,c)]
  | (f,v)::rest =>
    if e == f then if c+v == 0 then rest else (e,c+v)::rest
    else (f,v)::insertTerm e c rest

def add (p q : Poly) : Poly := q.foldl (fun acc (e,c) => insertTerm e c acc) p
def neg (p : Poly) : Poly := p.map fun (e,c) => (e,-c)
def scalar (u : Nat) (z : Int) : Poly := insertTerm (List.replicate u 0) z []
def mul (p q : Poly) : Poly := p.foldl (fun acc (e,c) =>
  q.foldl (fun acc (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) acc) acc) []
def product (u : Nat) (ps : List Poly) : Poly := ps.foldl mul (scalar u 1)

def mismatches (x y : Address) : Exponent := List.zipWith (fun a b => if a == b then 0 else 1) x y

structure LinearTerm where
  varId : Nat
  coefficient : Int
  degree : Exponent
  deriving Repr

structure Incidence where
  edge : Edge
  copy : Nat
  mask : Mask
  positive : Bool
  terms : List LinearTerm
  deriving Repr

structure Prepared where
  placement : Placement
  keys : List Mask
  blocks : List (List Slot)
  incidences : List Incidence
  d : Nat
  deriving Repr

def prepare (p : Placement) (d : Nat) (f : Formula) : Prepared :=
  let bs := copies p
  let ins := bs.zipIdx.flatMap fun (b,i) => b.map fun s =>
    let pred := p.predicates[s.edge.1]!
    let lit := (f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)
    let terms := b.filterMap fun t =>
      let c := GIR.Linear.coefficient s.mask t.mask d
      if c == 0 then none else some ⟨t.edge.2,c,mismatches pred p.variables[t.edge.2]!⟩
    ⟨s.edge,i,s.mask,(lit.map Prod.snd).getD false,terms⟩
  ⟨p,hintKeys (2*p.k) d,bs,ins,d⟩

abbrev Hints := List (List Int)

def hintVector (keys : List Mask) (b : List Slot) (x : Nat → Bool) (side : Slot → Bool) :
    List Int := keys.map fun u =>
  ((b.filter fun s => side s && disjoint u s.mask && x s.edge.2).length : Int)

def hintDomains (p : Prepared) : List (List Int) :=
  p.blocks.flatMap fun b => p.keys.map fun _ => (List.range (b.length+1)).map Int.ofNat

/-- Enumerate a Cartesian product incrementally, without materializing it. -/
def foldChoices (f : List α → β → β) : List (List α) → List α → β → β
  | [],acc,z => f acc.reverse z
  | dom::rest,acc,z => dom.foldl (fun a v => foldChoices f rest (v::acc) a) z

def unpack (width : Nat) : Nat → List Int → Hints
  | 0,_ => []
  | n+1,xs => xs.take width :: unpack width n (xs.drop width)

/-- Enumerate only masks of weight at most cap; no rejected high-weight leaves. -/
def foldMasks (f : Mask → β → β) : Nat → Nat → Mask → β → β
  | 0,_,acc,z => f acc.reverse z
  | n+1,cap,acc,z =>
    let z' := foldMasks f n cap (false::acc) z
    if cap == 0 then z' else foldMasks f n (cap-1) (true::acc) z'

def linearPart (p : Prepared) (eta : Hints) (axis : Nat) (remote : Bool)
    (i : Incidence) (x : Nat → Bool) : Poly :=
  let u := 2*p.placement.k
  let c := if remote then 0 else GIR.Linear.constant i.mask p.d
    (fun s => lookup p.keys eta[i.copy]! s)
  i.terms.foldl (fun acc t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      insertTerm t.degree t.coefficient acc else acc) (scalar u c)

/-- A clause's polynomial is 1 minus its unsatisfied-literal product.
    Selecting remote incidences differentiates that product once at each
    selected slot. Empty selection includes the constant term 1. -/
def clausePart (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) : Poly :=
  let u := 2*p.placement.k
  let ins := selected.filter (fun e => e.1.edge.1 == row)
  let factors := ins.map fun (i,b) =>
    if b then scalar u (if i.positive then -1 else 1) else
      let l := linearPart p eta axis false i x
      if i.positive then add (scalar u 1) (neg l) else l
  let v := neg (product u factors)
  if ins.any Prod.snd then v else add (scalar u 1) v

def localChecks (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) : Bool :=
  p.blocks.zipIdx |>.all fun (b,i) =>
    match b.head? with
    | none => true
    | some s =>
      let l := s.labels.1[axis]!
      let r := s.labels.2[axis]!
      (color != l || hintVector p.keys b x (fun t => !t.mask[axis]!) == gamma[i]!) &&
      (color != r || List.zipWith (·+·) gamma[i]!
        (hintVector p.keys b x (fun t => t.mask[axis]!)) == eta[i]!)

/-- Each local factor uses only variables in its own cluster. In particular
    remote linear terms use the original requested variable's cluster. -/
def clusterSum (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) : Poly :=
  let u := 2*p.placement.k
  let vars := (List.range p.placement.variables.length).filter fun j =>
    p.placement.variables[j]![axis]! == color
  let rows := (List.range p.placement.predicates.length).filter fun i =>
    p.placement.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    p.placement.variables[i.edge.2]![axis]! == color
  (words vars.length).foldl (fun acc bits =>
    let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
    if localChecks p eta gamma axis color assignment then
      let locals := rows.map fun i => clausePart p eta axis i selected assignment
      let rs := remotes.map fun (i,_) => linearPart p eta axis true i assignment
      add acc (product u (locals ++ rs))
    else acc) []

/-- First low-degree coordinate owns the monomial. This counts its complete
    signed coefficient once, not one copy per qualifying axis. -/
def owner (cap : Nat) (e : Exponent) : Option Nat :=
  (e.zipIdx.find? (fun (d,_) => d ≤ cap)).map Prod.snd

def contract (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : Mask) : Int :=
  let selected := p.incidences.zip selection
  let prod := product (2*p.placement.k) ((List.range p.placement.g).map fun color =>
    clusterSum p eta gamma axis color selected)
  ((prod.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum

/-- Actual geographic algorithm, with explicit parameters. No global
    assignment enumeration, no default count on failed admission. -/
def countPrepared (p : Prepared) (cap : Nat) : Int :=
  let domains := hintDomains p
  let unpackHints := unpack p.keys.length p.blocks.length
  foldChoices (fun etaFlat sum =>
    let eta := unpackHints etaFlat
    (List.range (2*p.placement.k)).foldl (fun sum axis =>
      foldChoices (fun gammaFlat sum =>
        let gamma := unpackHints gammaFlat
        foldMasks (fun mask sum => sum + contract p eta gamma axis cap mask)
          p.incidences.length cap [] sum) domains [] sum) sum) domains [] 0

/-- Verify the actual placement and that every nonzero linear coefficient
    has the 2-local support and distance bound needed for ownership. -/
def supportOK (p : Prepared) (cap : Nat) : Bool :=
  p.incidences.all (fun i => i.terms.all (fun t =>
    t.degree.length == 2*p.placement.k &&
    (List.range (2*p.placement.k)).all (fun a =>
      p.placement.variables[t.varId]![a]! == p.placement.predicates[i.edge.1]![a]! ||
      p.placement.variables[t.varId]![a]! == p.placement.variables[i.edge.2]![a]!))) &&
  (p.incidences.map (fun i => (i.terms.map (fun t => t.degree.sum)).foldl max 0)).sum ≤
    (2*p.placement.k)*cap

/-- Finite-parameter executable gate. `cap` must cover the marker-degree
    average; this is checked using the actual coefficients, not guessed. -/
def countRun (g k d cap n : Nat) (f : Formula) : Option Nat := do
  let rows := f.map (List.map Prod.fst)
  if !validGraph n rows || d ≥ k then none else
  let p := place g k n rows
  if !placementOK n rows p || !balanceOK n rows p then none else
  let prep := prepare p d f
  if !supportOK prep cap then none else
  let z := countPrepared prep cap
  if z < 0 then none else some z.toNat

/-- The asymptotic route uses the theorem's rational delta and g, checks
    actual advice padding, and rejects a failed admission without a fallback.
    The explicit witness may be enormous; this is not a practical scheduler. -/
def admittedRun (a b g n : Nat) (f : Formula) : Option Nat := do
  if !(0 < a && 2*a < b && 2 ≤ g) then none else
  let k := universalK (4*b)
  let d := universalD a (4*b)
  let cap := 3*a*n/b
  let rows := f.map (List.map Prod.fst)
  if !validGraph n rows then none else
  let p := place g k n rows
  if !placementOK n rows p || !balanceOK n rows p || !globalBudgetOK n d a b p then
    none
  else
    let prep := prepare p d f
    if !supportOK prep cap then none else
    let z := countPrepared prep cap
    if z < 0 then none else some z.toNat

/-- Independent tiny-input oracle for tests only; never used by countRun. -/
def oracle (n : Nat) (f : Formula) : Nat :=
  ((words n).filter fun x => f.all fun row => row.any fun (j,b) => x[j]! == b).length

#eval countRun 2 1 0 1 2 [[(0,true),(1,true)]]
#eval countRun 2 1 0 2 2 [[(0,true)],[(1,false)]]
#eval countRun 2 1 0 0 2 []
#eval countRun 2 1 0 0 1 [[]]
#eval countRun 2 1 0 2 2 [[(0,true),(1,true)],[(0,false),(1,false)]]
end GIR.Counting
