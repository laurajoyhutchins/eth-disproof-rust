import QueryStreamConstructiveDFS
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.EncodingBounds

/-! Totality of the outer traversal given a total terminal query service.
The original potential supplies the stopping bound; no user-selected fuel,
arbitrary count on refusal, or exhaustive assignment fallback is introduced. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.QueryStreamTotality

open SAT DisjointBranch SparseCountProgram ConstructiveDFS

variable {n : ℕ}

/-- Empty and zero-variable CNFs need no hash selection or ring arithmetic. -/
def terminalRun (query : CNF (Fin n) → Option ℕ) (F : CNF (Fin n)) :
    Option ℕ :=
  if F = ∅ then some (2^n)
  else if n = 0 then some 0
  else query F

theorem terminalRun_sound (M : ℕ) (query : CNF (Fin n) → Option ℕ)
    (h : ∀ F, F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      ∀ c, query F = some c → c = count F) :
    Sound M (terminalRun query) := by
  intro F hs c hc
  by_cases he : F = ∅
  · subst F
    simpa [terminalRun, count_empty] using hc.symm
  · by_cases hn : n = 0
    · subst n
      simpa [terminalRun, he, count_zero_variables] using hc.symm
    · exact h F he (Nat.pos_of_ne_zero hn) hs c
        (by simpa [terminalRun, he, hn] using hc)

theorem terminalRun_complete (M : ℕ) (query : CNF (Fin n) → Option ℕ)
    (h : ∀ F, F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      query F = some (count F)) :
    Complete M (terminalRun query) := by
  intro F hs
  by_cases he : F = ∅
  · subst F
    simp [terminalRun, count_empty]
  · by_cases hn : n = 0
    · subst n
      simp [terminalRun, he, count_zero_variables]
    · simp [terminalRun, he, hn, h F he (Nat.pos_of_ne_zero hn) hs]

/-- Compute the conservative original potential from the normalized root.
    No externally supplied termination fuel is needed. -/
def rootFuel (F : CNF (Fin n)) : ℕ :=
  potential (initial (normalize F))

def countAutoRun (M : ℕ) (query : CNF (Fin n) → Option ℕ)
    (F : CNF (Fin n)) : Option ℕ :=
  countRun M (rootFuel F) (terminalRun query) F

theorem countAutoRun_sound (M : ℕ) (query : CNF (Fin n) → Option ℕ)
    (h : ∀ F, F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      ∀ c, query F = some c → c = count F)
    (F : CNF (Fin n)) (c : ℕ) (hc : countAutoRun M query F = some c) :
    c = count F :=
  countRun_sound M (rootFuel F) (terminalRun query)
    (terminalRun_sound M query h) F c hc

theorem countAutoRun_complete (M : ℕ) (hM : 2 ≤ M)
    (query : CNF (Fin n) → Option ℕ)
    (h : ∀ F, F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      query F = some (count F)) (F : CNF (Fin n)) :
    countAutoRun M query F = some (count F) :=
  countRun_complete M hM (terminalRun query) (terminalRun_complete M query h)
    F (rootFuel F) le_rfl

/-- A total callback certificate concerns only the nontrivial terminal
    queries. The count is produced by the executable traversal, not the proof.
    Option.get has a proof of success; it is not a default-zero fallback. -/
def countSATWith (M : ℕ) (hM : 2 ≤ M) (query : CNF (Fin n) → Option ℕ)
    (h : ∀ F, F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      query F = some (count F)) (F : CNF (Fin n)) : ℕ :=
  (countAutoRun M query F).get (by rw [countAutoRun_complete M hM query h F]; rfl)

theorem countSATWith_correct (M : ℕ) (hM : 2 ≤ M) (query : CNF (Fin n) → Option ℕ)
    (h : ∀ F, F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      query F = some (count F)) (F : CNF (Fin n)) :
    countSATWith M hM query h F = count F := by
  unfold countSATWith
  generalize he : countAutoRun M query F = result
  have hc := countAutoRun_complete M hM query h F
  rw [he] at hc
  subst result
  rfl

example : terminalRun (n := 4) (fun _ => none) ∅ = some 16 := by decide
example : terminalRun (n := 0) (fun _ => none) ∅ = some 1 := by decide

#print axioms terminalRun_sound
#print axioms terminalRun_complete
#print axioms countAutoRun_sound
#print axioms countAutoRun_complete
#print axioms countSATWith_correct

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.QueryStreamTotality
