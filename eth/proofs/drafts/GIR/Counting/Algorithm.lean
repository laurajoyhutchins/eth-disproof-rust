import GIR.Counting.ClusterContraction

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

def owned {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : ContractionCandidate P g u S) (eta : Fin S.r → Fin S.hlen → Int)
    (κ : Nat) : Polynomial u :=
  (List.finRange u).flatMap fun a =>
    (A.truncated eta a κ).filter (fun term => owner term.1 κ == some a)

def signedCount {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : ContractionCandidate P g u S) (κ : Nat) : Int :=
  sumInt A.adviceCandidates (fun eta => oneEval (owned A eta κ))

/-- Refuse a negative signed total rather than silently clamping it to zero. -/
def run {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : ContractionCandidate P g u S) (κ : Nat) : Option Nat :=
  let z := signedCount A κ
  if 0 ≤ z then some z.toNat else none

theorem owned_coeff_eq_marked_coeff {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : ContractionCandidate P g u S) (κ : Nat) (hu : 0 < u)
    (hd : ∀ eta ∈ A.adviceCandidates, ∀ v,
      coeff (markedReferencePolynomial (P := P) S eta) v ≠ 0 → totalDegree v < u*(κ+1))
    (ht : truncationCorrect A κ) (eta : Fin S.r → Fin S.hlen → Int)
    (he : eta ∈ A.adviceCandidates) (v : Exponent u) :
    coeff (owned A eta κ) v = coeff (markedReferencePolynomial (P := P) S eta) v := by
  sorry

theorem run_eq_some_referenceCount {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : ContractionCandidate P g u S) (κ : Nat) (hu : 0 < u)
    (ha : HasAdviceCodec S)
    (hl : predicateLocal P) (he : HasExactRetrieval S)
    (hd : ∀ eta ∈ A.adviceCandidates, ∀ v,
      coeff (markedReferencePolynomial (P := P) S eta) v ≠ 0 → totalDegree v < u*(κ+1))
    (ht : truncationCorrect A κ) :
    run A κ = some (referenceCount P) := by
  sorry

end GIR.ProofObligations
