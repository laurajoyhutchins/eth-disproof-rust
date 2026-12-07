import GIR.Counting.Problem
import GIR.Algebra.FiniteFolds

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

-- A multilinear truth table expansion: each term selects a subset of
-- actual incident variables exactly once; signed coefficients are Int.
abbrev Factor (G : Graph) := List (List (Fin G.n) × Int)

def evalFactor {G : Graph} (f : Factor G) (x : Assignment G) : Int :=
  sumInt f (fun t => t.2 * prodInt t.1 x)

def factorSupported {G : Graph} (i : Fin G.m) (f : Factor G) : Prop :=
  ∀ t ∈ f, t.1.Nodup ∧ ∀ j ∈ t.1, (i,j) ∈ G.edges

/-- Enumerate the actual neighborhood, never the full variable set. -/
def neighbors {G : Graph} (i : Fin G.m) : List (Fin G.n) :=
  (List.finRange G.n).filter (fun j => (i,j) ∈ G.edges)

def subsetVariables {G : Graph} (js : List (Fin G.n)) (bits : Mask) :
    List (Fin G.n) :=
  ((js.zip bits).filter (fun z => z.2)).map Prod.fst

/-- Boolean Möbius transform on a reader's finite truth table. -/
def multilinearExpansion (P : Problem) (i : Fin P.graph.m) : Factor P.graph :=
  let js := neighbors i
  let masks := words js.length
  masks.map fun b =>
    let J := subsetVariables js b
    (J, sumInt (masks.filter (fun a => subset a b)) fun a =>
      let A := subsetVariables js a
      let sign : Int := if (weight b - weight a) % 2 = 0 then 1 else -1
      sign * (if P.predicate i (fun j => if j ∈ A then 1 else 0) then 1 else 0))

theorem multilinearExpansion_supported (P : Problem) (i : Fin P.graph.m) :
    factorSupported i (multilinearExpansion P i) := by
  sorry

theorem eval_multilinearExpansion_eq_predicate (P : Problem)
    (hl : predicateLocal P) (i : Fin P.graph.m) (x : Assignment P.graph)
    (hx : binary x) :
    evalFactor (multilinearExpansion P i) x = if P.predicate i x then 1 else 0 := by
  sorry

end GIR.ProofObligations
