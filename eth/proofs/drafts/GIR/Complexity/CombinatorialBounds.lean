import GIR.Counting.ClusterContraction
import GIR.RobustRetrieval.Parameters

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

-- Section 4.6 and Remark 9. Count actual loop domains before bounding
-- arithmetic, allocation, lookup, construction and all intermediate widths.
def lowSubsets (n κ : Nat) : Nat := choosePrefix n κ

def loopEnvelope (n g u r b κ C : Nat) : Nat :=
  2^(r*b) * 2^(r*b) * u * lowSubsets (3*n) κ *
    g * 2^((n+C+g-1)/g) * (3*n+1)^u

theorem lowSubsets_mono (m n κ : Nat) (h : m ≤ n) :
    lowSubsets m κ ≤ lowSubsets n κ := by
  sorry

theorem monomial_box_size_eq_pow (u n : Nat) :
    ((List.range (3*n+1)).length)^u = (3*n+1)^u := by
  sorry

theorem adviceCandidates_length_le_pow_bits {P : Problem} {g u : Nat}
    {S : Scheme P.graph g u} (A : ContractionCandidate P g u S)
    (hn : A.adviceCandidates.Nodup)
    (hc : ∀ eta ∈ A.adviceCandidates, ∀ c : Fin S.r,
      ∃ x : Assignment P.graph, binary x ∧ eta c = S.hint c x)
    (he : ∀ c x, binary x → (S.encode (S.hint c x)).length = S.b)
    (hi : ∀ c c' x y, binary x → binary y →
      S.encode (S.hint c x) = S.encode (S.hint c' y) →
      S.hint c x = S.hint c' y) :
    A.adviceCandidates.length ≤ 2^(S.r*S.b) := by
  sorry

theorem partialCandidates_length_le_pow_bits {P : Problem} {g u : Nat}
    {S : Scheme P.graph g u} (A : ContractionCandidate P g u S) (a : Fin u)
    (hn : (A.partialCandidates a).Nodup)
    (hc : ∀ eta ∈ A.partialCandidates a, ∀ c : Fin S.r,
      ∃ x : Assignment P.graph, binary x ∧ eta c = S.hint c x)
    (he : ∀ c x, binary x → (S.encode (S.hint c x)).length = S.b)
    (hi : ∀ c c' x y, binary x → binary y →
      S.encode (S.hint c x) = S.encode (S.hint c' y) →
      S.hint c x = S.hint c' y) :
    (A.partialCandidates a).length ≤ 2^(S.r*S.b) := by
  sorry
structure FiniteParameters where
  g : Nat
  u : Nat
  r : Nat
  b : Nat
  κ : Nat
  slack : Nat

def envelope (n : Nat) (p : FiniteParameters) : Nat :=
  loopEnvelope n p.g p.u p.r p.b p.κ p.slack

-- Fixed-rate mathematical bound for the counting loops, not construction.
-- Parameters may depend on n via actual scheme dimensions r and slack;
-- g,u and slack here are uniform constants for the selected rate.
theorem exists_fixed_parameters_for_exponential_rate_bound (epsDen : Nat) (he : 0 < epsDen) :
    ∃ p q g u C D B : Nat, 0 < p ∧ 2*p < q ∧
      2 ≤ g ∧ 0 < u ∧ 0 < B ∧
      ∀ n r b κ : Nat, q*r*b ≤ p*n → q*κ ≤ 3*p*n →
        loopEnvelope n g u r b κ C ≤ B*(n+1)^D*2^((n+epsDen-1)/epsDen) := by
  sorry

end GIR.ProofObligations
