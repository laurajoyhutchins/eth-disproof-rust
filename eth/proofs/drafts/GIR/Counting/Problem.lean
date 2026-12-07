import GIR.Geography.IncidenceGraph

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

structure Problem where
  graph : Graph
  predicate : Fin graph.m → Assignment graph → Bool

def predicateLocal (P : Problem) : Prop :=
  ∀ i x y, (∀ j, (i,j) ∈ P.graph.edges → x j = y j) →
    P.predicate i x = P.predicate i y

def maskAssignment (G : Graph) (s : Mask) : Assignment G :=
  fun j => if s[j.val]?.getD false then 1 else 0

def referenceCount (P : Problem) : Nat :=
  ((words P.graph.n).filter (fun s =>
    (List.finRange P.graph.m).all (fun i => P.predicate i (maskAssignment P.graph s)))).length

end GIR.ProofObligations
