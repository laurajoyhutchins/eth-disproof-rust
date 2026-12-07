import GirRobustRetrieval

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

def sumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

def prodInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc * f x) 1

end GIR.ProofObligations
