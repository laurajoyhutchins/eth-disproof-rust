import GIR.Counting.MarkedPolynomial

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

-- Cluster factorization using the same reference assignment enumeration.
-- The executable implementation must enumerate only the local assignments,
-- not the full words list appearing on the left of this identity.
def clusterAssignments {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) : List (Assignment G) :=
  let js := (List.finRange G.n).filter (fun j => c.variable j a == s)
  (words js.length).map (fun bits j =>
    if c.variable j a = s then
      if bits[(js.idxOf j)]?.getD false then 1 else 0
    else 0)

theorem sum_assignment_products_eq_product_cluster_sums {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (W : Fin g → Assignment G → Int)
    (h : ∀ s, localFunction c a s (W s)) :
    sumInt (words G.n) (fun bits =>
      prodInt (List.finRange g) (fun s => W s (maskAssignment G bits))) =
    prodInt (List.finRange g) (fun s => sumInt (clusterAssignments c a s) (W s)) := by
  sorry

/-- Unimplemented fast contraction boundary. Unlike the former pipeline,
    neither the reference polynomial, ownership nor final count is a field. -/
structure ContractionCandidate (P : Problem) (g u : Nat) (S : Scheme P.graph g u) where
  adviceCandidates : List (Fin S.r → Fin S.hlen → Int)
  partialCandidates : Fin u → List (Fin S.r → Fin S.hlen → Int)
  truncated : (Fin S.r → Fin S.hlen → Int) → Fin u → Nat → Polynomial u

def truncationCorrect {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : ContractionCandidate P g u S) (κ : Nat) : Prop :=
  ∀ eta ∈ A.adviceCandidates, ∀ a v,
    coeff (A.truncated eta a κ) v =
      if v a ≤ κ then coeff (markedReferencePolynomial S eta) v else 0

end GIR.ProofObligations
