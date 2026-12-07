import GirRobustRetrievalPacket

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let row := pascalRow n
    List.zipWith (· + ·) (0 :: row) (row ++ [0])

def choose (n j : Nat) : Nat := (pascalRow n)[j]?.getD 0

def choosePrefix (n d : Nat) : Nat :=
  (List.range (d+1)).foldl (fun acc j => acc + choose n j) 0

def compactBudgetOK (k d p q : Nat) : Bool :=
  decide (0 < k ∧ 0 < p ∧ 2*p < q ∧ d < k ∧
    q * (choosePrefix (2*k) d * packetWidth k) ≤ p * choose (2*k) k ∧
    (q-p)*k ≤ q*(d+1))

def relativeDistanceCutoff (k p q : Nat) : Nat := k - (p*k/q) - 1

theorem weight_layer_length_eq_choose (n j : Nat) :
    ((words n).filter (fun s => weight s == j)).length = choose n j := by
  sorry

theorem addresses_length_eq_central_choose (k : Nat) :
    (addresses k).length = choose (2*k) k := by
  sorry

theorem hintKeys_length_eq_choosePrefix (n d : Nat) :
    (hintKeys n d).length = choosePrefix n d := by
  sorry

theorem compactBudgetOK_eq_budgetOK (k d p q : Nat) :
    compactBudgetOK k d p q = budgetOK k d p q := by
  sorry

theorem two_pow_le_width_mul_central_choose (k : Nat) :
    2^(2*k) ≤ (2*k+1)*choose (2*k) k := by
  sorry

theorem relativeDistanceCutoff_lt_and_distance_bound (k p q : Nat)
    (hk : 0 < k) (hp : 0 < p) (hq : 2*p < q) :
    relativeDistanceCutoff k p q < k ∧
    (q-p)*k ≤ q*(relativeDistanceCutoff k p q+1) := by
  sorry

-- Integer-only eventual tail bound. Stronger analytic Chernoff estimates
-- can prove this, but the executable selector needs precisely this inequality.
theorem advice_bit_budget_eventually (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    ∃ K : Nat, 0 < K ∧ ∀ k : Nat, K ≤ k →
      q * (choosePrefix (2*k) (relativeDistanceCutoff k p q) * packetWidth k)
        ≤ p * choose (2*k) k := by
  sorry

theorem exists_admitted_retrieval_parameters (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    ∃ k : Nat, budgetOK k (relativeDistanceCutoff k p q) p q = true := by
  sorry

-- A bounded implementation is deliberately exposed as a candidate search:
-- selecting a sufficient bound and proving it sufficient remain separate.
def findAdmittedHalfWidth (p q limit : Nat) : Option Nat :=
  (List.range (limit+1)).find? (fun k => compactBudgetOK k (relativeDistanceCutoff k p q) p q)

theorem findAdmittedHalfWidth_sound (p q limit k : Nat) :
    findAdmittedHalfWidth p q limit = some k →
      budgetOK k (relativeDistanceCutoff k p q) p q = true := by
  sorry

theorem findAdmittedHalfWidth_complete (p q limit : Nat) :
    (∃ k : Nat, k ≤ limit ∧ budgetOK k (relativeDistanceCutoff k p q) p q = true) →
      ∃ k : Nat, findAdmittedHalfWidth p q limit = some k := by
  sorry

/-- Conservative explicit half-width candidate. The Chernoff proof must
    establish this bound; no search or classical witness is hidden here. -/
def candidateHalfWidth (q : Nat) : Nat := 32*q^5

def selectParameters (p q : Nat) : Nat × Nat :=
  let k := candidateHalfWidth q
  (k, relativeDistanceCutoff k p q)

theorem selectParameters_admitted (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    budgetOK (selectParameters p q).1 (selectParameters p q).2 p q = true := by
  sorry

end GIR.ProofObligations
