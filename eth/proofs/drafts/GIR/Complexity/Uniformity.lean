import GIR.Reduction.Occurrence
import GIR.Complexity.CombinatorialBounds

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

def bounded3 (F : CNF) : Prop :=
  width3 F ∧ ∀ j, occurrences F j ≤ 3
-- These are final interface predicates, not assertions of their existence.
-- Instantiate on the same concrete execution only after operational metering
-- and the source-to-Rust refinement are available.
def exactCounter (run : CNF → Nat) : Prop :=
  ∀ F : CNF, bounded3 F → run F = cnfCount F

def uniformBitBound (bitCost : CNF → Nat) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q →
    ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, bounded3 F →
      bitCost F ≤ C * (F.n + F.clauses.length + 1)^d *
        2^((p*F.n + q-1)/q)

-- Remaining non-propositional construction gaps: implement the complete
-- bounded counter, give an operational bit trace for that implementation,
-- prove totality and uniformBitBound for that trace, then lift with the
-- occurrence reduction and the repository's existing disjoint sparsifier.
-- Corollary 12 is decision ETH; exact counting requires disjoint branches.

end GIR.ProofObligations
