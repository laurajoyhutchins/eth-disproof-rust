import GirRobustRetrieval

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

structure Graph where
  n : Nat
  m : Nat
  edges : List (Fin m × Fin n)

abbrev Edge (G : Graph) := Fin G.m × Fin G.n
abbrev Incidence (G : Graph) := {e : Edge G // e ∈ G.edges}
abbrev Address (g u : Nat) := Fin u → Fin g
abbrev Assignment (G : Graph) := Fin G.n → Int

def degree3 (G : Graph) : Prop :=
  G.edges.Nodup ∧
  (∀ i : Fin G.m, (G.edges.filter (fun e => e.1 == i)).length ≤ 3) ∧
  (∀ j : Fin G.n, (G.edges.filter (fun e => e.2 == j)).length ≤ 3)
theorem edges_length_le_three_mul_variables (G : Graph) (h : degree3 G) :
    G.edges.length ≤ 3*G.n := by
  sorry

def binary {G : Graph} (x : Assignment G) : Prop :=
  ∀ j, x j = 0 ∨ x j = 1

end GIR.ProofObligations
