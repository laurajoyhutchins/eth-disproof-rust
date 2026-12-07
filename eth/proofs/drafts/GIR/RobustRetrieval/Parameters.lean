import GirAdviceBound

/-! Draft GIR proof obligations. The parameter adapter reuses qualified
main modules; two stronger auxiliary statements remain unqualified. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

-- Retain the draft interface, not a second Pascal implementation.
def choose (n j : Nat) : Nat := (statsRun n j).1

def choosePrefix (n d : Nat) : Nat := (statsRun n d).2

abbrev compactBudgetOK := GIR.RobustRetrieval.compactBudgetOK

def relativeDistanceCutoff (k p q : Nat) : Nat := k - (p*k/q) - 1

theorem weight_layer_length_eq_choose (n j : Nat) :
    ((words n).filter (fun s => weight s == j)).length = choose n j := by
  rw [choose, statsRun_correct, weight_filter_length]

theorem addresses_length_eq_central_choose (k : Nat) :
    (addresses k).length = choose (2*k) k := weight_layer_length_eq_choose _ _

theorem hintKeys_length_eq_choosePrefix (n d : Nat) :
    (hintKeys n d).length = choosePrefix n d := by
  rw [choosePrefix, statsRun_correct, hintKeys_length]

theorem compactBudgetOK_eq_budgetOK (k d p q : Nat) :
    compactBudgetOK k d p q = budgetOK k d p q := compactBudgetOK_eq _ _ _ _

theorem two_pow_le_width_mul_central_choose (k : Nat) :
    2^(2*k) ≤ (2*k+1)*choose (2*k) k := by
  sorry

theorem relativeDistanceCutoff_lt_and_distance_bound (k p q : Nat)
    (hk : 0 < k) (hp : 0 < p) (hq : 2*p < q) :
    relativeDistanceCutoff k p q < k ∧
    (q-p)*k ≤ q*(relativeDistanceCutoff k p q+1) := by
  have hq0 : 0 < q := by omega
  have hdiv : p*k/q < k := (Nat.div_lt_iff_lt_mul hq0).mpr (by
    rw [Nat.mul_comm k q]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hk)
  have hd : relativeDistanceCutoff k p q+1 = k-p*k/q := by
    unfold relativeDistanceCutoff; omega
  constructor
  · unfold relativeDistanceCutoff
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hdiv) (by decide : 0 < 1))
      (Nat.sub_le _ _)
  · rw [hd, Nat.sub_mul, Nat.mul_sub]
    have h := Nat.div_mul_le_self (p*k) q
    rw [Nat.mul_comm (p*k/q) q] at h
    omega

-- Stronger eventual statement, not required by the verified explicit schedule.
theorem advice_bit_budget_eventually (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    ∃ K : Nat, 0 < K ∧ ∀ k : Nat, K ≤ k →
      q * (choosePrefix (2*k) (relativeDistanceCutoff k p q) * packetWidth k)
        ≤ p * choose (2*k) k := by
  sorry

theorem exists_admitted_retrieval_parameters (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    ∃ k : Nat, budgetOK k (relativeDistanceCutoff k p q) p q = true :=
  ⟨universalK q, universal_advice_bound p q hp hq⟩

-- Optional bounded minimization, not needed to construct a valid witness.
def findAdmittedHalfWidth (p q limit : Nat) : Option Nat :=
  (List.range (limit+1)).find? (fun k => compactBudgetOK k (relativeDistanceCutoff k p q) p q)

theorem findAdmittedHalfWidth_sound (p q limit k : Nat) :
    findAdmittedHalfWidth p q limit = some k →
      budgetOK k (relativeDistanceCutoff k p q) p q = true := by
  intro h
  have hh : compactBudgetOK k (relativeDistanceCutoff k p q) p q = true :=
    List.find?_some (p := fun j => compactBudgetOK j (relativeDistanceCutoff j p q) p q) h
  exact (compactBudgetOK_eq_budgetOK k (relativeDistanceCutoff k p q) p q) ▸ hh

theorem findAdmittedHalfWidth_complete (p q limit : Nat) :
    (∃ k : Nat, k ≤ limit ∧ budgetOK k (relativeDistanceCutoff k p q) p q = true) →
      ∃ k : Nat, findAdmittedHalfWidth p q limit = some k := by
  rintro ⟨k,hk,hb⟩
  cases h : findAdmittedHalfWidth p q limit with
  | some j => exact ⟨j,rfl⟩
  | none =>
    have hf := List.find?_eq_none.mp h k (List.mem_range.mpr (by omega))
    rw [compactBudgetOK_eq_budgetOK] at hf
    exact False.elim (hf hb)

abbrev candidateHalfWidth := universalK

def selectParameters (p q : Nat) : Nat × Nat := (universalK q, universalD p q)

theorem selectParameters_admitted (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    budgetOK (selectParameters p q).1 (selectParameters p q).2 p q = true :=
  universal_advice_bound p q hp hq

#print axioms weight_layer_length_eq_choose
#print axioms addresses_length_eq_central_choose
#print axioms hintKeys_length_eq_choosePrefix
#print axioms compactBudgetOK_eq_budgetOK
#print axioms relativeDistanceCutoff_lt_and_distance_bound
#print axioms exists_admitted_retrieval_parameters
#print axioms findAdmittedHalfWidth_sound
#print axioms findAdmittedHalfWidth_complete
#print axioms selectParameters_admitted

end GIR.ProofObligations
