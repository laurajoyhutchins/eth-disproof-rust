import GIR.Algebra.FiniteFolds

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

abbrev Exponent (u : Nat) := Fin u → Nat
abbrev Polynomial (u : Nat) := List (Exponent u × Int)

def coeff {u : Nat} (P : Polynomial u) (v : Exponent u) : Int :=
  sumInt P (fun term =>
    if (List.finRange u).all (fun a => term.1 a == v a) then term.2 else 0)

def totalDegree {u : Nat} (v : Exponent u) : Nat :=
  (List.finRange u).foldl (fun acc a => acc + v a) 0

def owner {u : Nat} (v : Exponent u) (κ : Nat) : Option (Fin u) :=
  (List.finRange u).find? (fun a => v a ≤ κ)

theorem exists_coordinate_le_of_totalDegree_lt {u : Nat} (hu : 0 < u)
    (v : Exponent u) (κ : Nat) (h : totalDegree v < u*(κ+1)) :
    ∃ a : Fin u, v a ≤ κ := by
  sorry

theorem coordinate_le_of_owner_eq_some {u : Nat} (v : Exponent u) (κ : Nat) (a : Fin u) :
    owner v κ = some a → v a ≤ κ := by
  sorry

theorem exists_owner_of_coordinate_le {u : Nat} (v : Exponent u) (κ : Nat) :
    (∃ a : Fin u, v a ≤ κ) → ∃ a : Fin u, owner v κ = some a := by
  sorry

def oneEval {u : Nat} (P : Polynomial u) : Int := sumInt P Prod.snd

end GIR.ProofObligations
