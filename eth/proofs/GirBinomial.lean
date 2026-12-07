import GirRobustRetrievalPacket

/-! Compact exact binomial cardinalities for the existing RIR addresses.
The specification uses Pascal's recurrence; the runtime uses consecutive
coefficients, retaining only the current coefficient and running sum. -/
namespace GIR.RobustRetrieval

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => binom n j + binom n (j+1)

def binomSum : Nat → Nat → Nat
  | n, 0 => binom n 0
  | n, j+1 => binomSum n j + binom n (j+1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_gt (n j : Nat) (h : n < j) : binom n j = 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp_all [binom]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [binom, ih j (by omega), ih (j+1) (by omega)]

theorem binom_pos (n j : Nat) (h : j ≤ n) : 0 < binom n j := by
  induction n generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    decide
  | succ n ih =>
    cases j with
    | zero => simp [binom]
    | succ j => have hj := ih j (by omega); rw [binom]; omega

theorem weight_filter_zero (n : Nat) : ((words n).filter (fun s => weight s == 0)).length = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [words, List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def, weight, Bool.false_eq_true, ite_false, ite_true,
      Nat.zero_add, ih]
    have h : (List.filter (fun a => (1 + weight a) == 0) (words n)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simp
    rw [h]; rfl

theorem weight_filter_length (n j : Nat) :
    ((words n).filter (fun s => weight s == j)).length = binom n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [words, weight, binom]
  | succ n ih =>
    cases j with
    | zero => rw [weight_filter_zero, binom_zero]
    | succ j =>
      simp only [words, List.filter_append, List.length_append, List.filter_map, List.length_map,
        Function.comp_def, weight, Bool.false_eq_true, ite_false, ite_true,
        Nat.zero_add]
      have he : (fun a : Mask => (1 + weight a) == j+1) = (fun a => weight a == j) := by
        funext a; simp [Nat.add_comm 1]
      rw [he, ih, ih, binom, Nat.add_comm]

theorem binomSum_zero (n : Nat) : binomSum n 0 = 1 := binom_zero n

theorem binomSum_succ_succ (n j : Nat) :
    binomSum (n+1) (j+1) = binomSum n (j+1) + binomSum n j := by
  induction j with
  | zero => simp [binomSum, binom_zero, binom]; omega
  | succ j ih => simp only [binomSum, binom] at *; omega

theorem hintKeys_length (n d : Nat) : (hintKeys n d).length = binomSum n d := by
  induction n generalizing d with
  | zero => induction d with
    | zero => decide
    | succ d ih => simpa [hintKeys, words, weight, binomSum, binom] using ih
  | succ n ih =>
    cases d with
    | zero =>
      unfold hintKeys
      have he : (fun s : Mask => decide (weight s ≤ 0)) = (fun s => weight s == 0) := by
        funext s
        by_cases h : weight s = 0 <;> simp [h]
      rw [he, weight_filter_zero, binomSum_zero]
    | succ d =>
      simp only [hintKeys, words, List.filter_append, List.length_append, List.filter_map,
        List.length_map, Function.comp_def, weight, Bool.false_eq_true, ite_false,
        ite_true, Nat.zero_add]
      have he : (fun a : Mask => decide (1 + weight a ≤ d+1)) =
          (fun a => decide (weight a ≤ d)) := by
        funext a
        by_cases h : weight a ≤ d
        · simp [h, show 1 + weight a ≤ d+1 by omega]
        · simp [h, show ¬ 1 + weight a ≤ d+1 by omega]
      rw [he]
      change (hintKeys n (d+1)).length + (hintKeys n d).length = _
      rw [ih, ih, binomSum_succ_succ]

theorem addresses_length (k : Nat) : (addresses k).length = binom (2*k) k :=
  weight_filter_length _ _

-- Pascal identity for consecutive coefficients; used to justify exact division.
theorem adjacent (n j : Nat) : binom n (j+1) * (j+1) = binom n j * (n-j) := by
  induction n generalizing j with
  | zero => cases j <;> simp [binom]
  | succ n ih =>
    cases j with
    | zero => simp [binom, binom_zero]; have h := ih 0; simp [binom_zero] at h; omega
    | succ j =>
      by_cases hj : j+1 ≤ n
      · have h0 := ih j
        have h1 := ih (j+1)
        have he : n+1-(j+1) = n-j := by omega
        rw [binom, binom, he, Nat.add_mul, Nat.add_mul]
        have he1 : n-j = (n-(j+1))+1 := by omega
        -- Normalize by distributing the extra unit in the left summand.
        grind [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc]
      · have h0 := binom_gt n (j+1) (by omega)
        have h1 := binom_gt n (j+2) (by omega)
        rw [binom, h0, h1, Nat.zero_add]
        have : n+1-(j+1) = 0 := by omega
        simp [this]

/-- Consecutive coefficient and inclusive sum, using exact integer division. -/
def stats (n : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | j+1 =>
    let prev := stats n j
    let next := prev.1 * (n-j) / (j+1)
    (next,prev.2+next)

theorem stats_correct (n j : Nat) : stats n j = (binom n j, binomSum n j) := by
  induction j with
  | zero => simp [stats, binom_zero, binomSum_zero]
  | succ j ih =>
    rw [stats, ih]
    simp only
    rw [← adjacent n j, Nat.mul_div_cancel _ (by omega : 0 < j+1)]
    rfl

/-- Tail-position loop. Only the current coefficient and sum are retained. -/
def statsLoop (n : Nat) : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, acc => acc
  | rem+1, j, acc =>
    let next := acc.1 * (n-j) / (j+1)
    statsLoop n rem (j+1) (next,acc.2+next)

theorem statsLoop_eq (n rem j : Nat) :
    statsLoop n rem j (stats n j) = stats n (j+rem) := by
  induction rem generalizing j with
  | zero => simp [statsLoop]
  | succ rem ih =>
    unfold statsLoop
    change statsLoop n rem (j+1) (stats n (j+1)) = _
    rw [ih]
    congr 1
    omega

def statsRun (n j : Nat) : Nat × Nat := statsLoop n j 0 (1,1)

theorem statsRun_correct (n j : Nat) : statsRun n j = (binom n j, binomSum n j) := by
  unfold statsRun
  change statsLoop n j 0 (stats n 0) = _
  rw [statsLoop_eq, Nat.zero_add, stats_correct]

def compactBudgetOK (k d p q : Nat) : Bool :=
  decide (0 < k ∧ 0 < p ∧ 2*p < q ∧ d < k ∧
    q * ((statsRun (2*k) d).2 * packetWidth k) ≤ p * (statsRun (2*k) k).1 ∧
    (q-p)*k ≤ q*(d+1))

theorem compactBudgetOK_eq (k d p q : Nat) : compactBudgetOK k d p q = budgetOK k d p q := by
  simp [compactBudgetOK, budgetOK, statsRun_correct, packetLength,
    hintKeys_length, addresses_length]

/-- Both retained numbers fit in at most n+1 binary bits. -/
theorem statsRun_bounds (n j : Nat) : (statsRun n j).1 ≤ 2^n ∧ (statsRun n j).2 ≤ 2^n := by
  rw [statsRun_correct, ← weight_filter_length, ← hintKeys_length, ← words_length]
  exact ⟨List.length_filter_le _ _, List.length_filter_le _ _⟩

def databaseSizeRun (k : Nat) : Nat := (statsRun (2*k) k).1

def adviceSizeRun (k d : Nat) : Nat := (statsRun (2*k) d).2 * packetWidth k

theorem databaseSizeRun_eq (k : Nat) : databaseSizeRun k = (addresses k).length := by
  rw [databaseSizeRun, statsRun_correct, addresses_length]

theorem adviceSizeRun_eq (k d : Nat) : adviceSizeRun k d = packetLength k d := by
  rw [adviceSizeRun, statsRun_correct, packetLength, hintKeys_length]

example : statsRun 0 0 = (1,1) := by decide
example : statsRun 4 2 = (6,11) := by decide
example : statsRun 4 5 = (0,16) := by decide
example : databaseSizeRun 10 = 184756 := by decide
example : compactBudgetOK 1 0 1 3 = false := by decide

#print axioms statsRun_bounds
#print axioms databaseSizeRun_eq
#print axioms adviceSizeRun_eq
#print axioms weight_filter_length
#print axioms hintKeys_length
#print axioms adjacent
#print axioms stats_correct
#print axioms statsRun_correct
#print axioms compactBudgetOK_eq

end GIR.RobustRetrieval
