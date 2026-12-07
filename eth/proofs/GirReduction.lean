import GirGeographicCount

/-! Lemma 10: replace each occurrence by its own variable and impose a
    directed implication cycle for the copies of each original variable.
    Unused ambient variables are accounted for separately. -/
namespace GIR.Reduction
open GIR.Counting

structure Reduced where
  n : Nat
  formula : Formula
  originals : List Nat
  unused : Nat
  deriving Repr

/-- Occurrences are numbered in source order; every position is distinct. -/
def numberRows : Formula → Nat → Formula
  | [],_ => []
  | row::rest,i => (row.zipIdx.map fun (l,j) => (i+j,l.2)) ::
    numberRows rest (i+row.length)

def cycle (ids : List Nat) : Formula :=
  match ids with
  | [] | [_] => []
  | a::b::rest => ((a::b::rest).zip (b::rest++[a])).map fun (j,k) =>
    [(j,false),(k,true)]

def reduce (n : Nat) (f : Formula) : Reduced :=
  let orig := f.flatten.map Prod.fst
  let ids := orig.zipIdx
  let groups := (List.range n).map fun j => (ids.filter (fun x => x.1 == j)).map Prod.snd
  ⟨orig.length,numberRows f 0 ++ groups.flatMap cycle,orig,
    n-orig.eraseDups.length⟩

def validInput (n : Nat) (f : Formula) : Bool :=
  f.all fun row => row.length ≤ 3 && row.all (fun l => l.1 < n)

/-- The geometric count receives the reduced formula, not the original
    formula. Multiply by the exact free-variable multiplicity. -/
def count3Run (g k d cap n : Nat) (f : Formula) : Option Nat := do
  if !validInput n f then none else
  let r := reduce n f
  let c ← GIR.Counting.countRun g k d cap r.n r.formula
  pure (2^r.unused*c)

/-- Local equality enforced by a closed chain of implications. -/
def chain (x : Nat → Bool) : Nat → List Nat → Bool
  | a,[] => !x a || x a
  | a,b::rest => (!x a || x b) && chain x b rest

/-- The path relation used for the cycle argument. -/
def path (x : Nat → Bool) : Nat → List Nat → Bool
  | _,[] => true
  | a,b::rest => (!x a || x b) && path x b rest

theorem path_true (x : Nat → Bool) (a : Nat) (ids : List Nat)
    (h : path x a ids = true) (ha : x a = true) : ∀ b ∈ ids, x b = true := by
  induction ids generalizing a with
  | nil => simp
  | cons b ids ih =>
    simp only [path,ha,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih b h.2 h.1 c hc

#eval reduce 4 [[(0,true),(1,true)],[(0,false)]]
#eval count3Run 2 1 0 2 4 [[(0,true),(1,true)],[(0,false)]]
#eval count3Run 2 1 0 0 4 []
#print axioms path_true
end GIR.Reduction
