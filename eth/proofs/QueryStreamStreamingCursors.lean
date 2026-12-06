import QueryStreamConstructiveHash
import QueryStreamConstructiveLeaf

/-! Tail-position cursor loops for the constructive kernels. The fuel is
the number of remaining visits, not a materialized range. The original
recurrences remain independent proof targets; no active workflow is changed. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamStreaming

open OAI SqrtLog SubexpLiftRing
open SqrtLog.MomentsProgram TruncatedRingProgram
open QueryStreamConstructiveLeaf QueryStreamConstructiveHash

/-- One accumulator and the current rank, with recursion in tail position. -/
def cursor {A : Type*} (step : ℕ → A → A) : ℕ → ℕ → A → A
  | 0, _, acc => acc
  | k+1, i, acc => cursor step k (i+1) (step i acc)

theorem cursor_append {A : Type*} (step : ℕ → A → A)
    (k i : ℕ) (acc : A) :
    cursor step (k+1) i acc = step (i+k) (cursor step k i acc) := by
  induction k generalizing i acc with
  | zero => simp [cursor]
  | succ k ih =>
    simp only [cursor]
    rw [ih (i+1) (step i acc)]
    congr 1
    omega

/-- Refusal terminates immediately, rather than looping over an absorbing
    failed state for the remainder of an exponential rank range. -/
def checkedCursor {A : Type*} (step : ℕ → A → Option A) :
    ℕ → ℕ → A → Option A
  | 0, _, acc => some acc
  | k+1, i, acc =>
    match step i acc with
    | none => none
    | some next => checkedCursor step k (i+1) next

theorem checkedCursor_append {A : Type*} (step : ℕ → A → Option A)
    (k i : ℕ) (acc : A) :
    checkedCursor step (k+1) i acc =
      (checkedCursor step k i acc).bind (step (i+k)) := by
  induction k generalizing i acc with
  | zero => simp [checkedCursor]
  | succ k ih =>
    simp only [checkedCursor]
    cases h : step i acc with
    | none => rfl
    | some next =>
      simp only [h]
      rw [ih (i+1) next]
      have he : i+1+k = i+(k+1) := by omega
      rw [he]

/-- The old scan's exact normalization order, without a stack of N pending
    recursive calls. No accepted candidate or prior dictionary is saved. -/
def headCursorRun (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t)
    (cache : SqrtLog.RingProgram.ScalarCache p t) {n d : ℕ}
    (accept : ℕ → Bool)
    (candidate : ℕ → List (Product.Entry n (baseWidth p t) d)) (N : ℕ) :=
  cursor (fun i acc =>
    if accept i then Normalize.run p t M cache (candidate i) acc else acc) N 0 []

theorem headCursorRun_eq (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t)
    (cache : SqrtLog.RingProgram.ScalarCache p t) {n d : ℕ}
    (accept : ℕ → Bool)
    (candidate : ℕ → List (Product.Entry n (baseWidth p t) d)) (N : ℕ) :
    headCursorRun p t M cache accept candidate N =
      headScan p t M cache accept candidate N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold headCursorRun at *
    rw [cursor_append, ih]
    simp only [Nat.zero_add, headScan]

/-- Compute a candidate once, and retain only the current strict argmin. -/
def hashCursorRun {R : Type} (evaluate : R → Option ℕ) (candidate : ℕ → R)
    (last : ℕ) : Option (R × ℕ) :=
  let first := candidate 0
  match evaluate first with
  | none => none
  | some score =>
    checkedCursor (fun i best =>
      let row := candidate i
      (evaluate row).map (fun c => HashGreedy.update best row c))
      last 1 (first, score)

theorem hashCursorRun_eq {R : Type} (evaluate : R → Option ℕ)
    (candidate : ℕ → R) (last : ℕ) :
    hashCursorRun evaluate candidate last = scanRun evaluate candidate last := by
  induction last with
  | zero =>
    unfold hashCursorRun scanRun
    cases evaluate (candidate 0) <;> rfl
  | succ k ih =>
    unfold hashCursorRun at *
    cases h : evaluate (candidate 0) with
    | none =>
      simp only [h] at ih ⊢
      simp [scanRun, ← ih]
    | some score =>
      simp only [h] at ih ⊢
      rw [checkedCursor_append, ih]
      cases hb : scanRun evaluate candidate k <;>
        simp [scanRun, hb, Nat.add_comm]

/-- Compare the entire key with every preceding rank, stopping on a match.
    The predicate is an executable callback; no Finset of ranks is built. -/
def firstMatch (matchKey : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k+1, i => if matchKey i then some i else firstMatch matchKey k (i+1)

theorem firstMatch_none_iff (matchKey : ℕ → Bool) (k i : ℕ) :
    firstMatch matchKey k i = none ↔
      ∀ j, i ≤ j → j < i+k → matchKey j = false := by
  induction k generalizing i with
  | zero => simp [firstMatch]
  | succ k ih =>
    cases he : matchKey i with
    | false =>
      simp only [firstMatch, he, Bool.false_eq_true, if_false, ih]
      constructor
      · intro h j hlo hhi
        by_cases hj : j = i
        · simpa [hj] using he
        · exact h j (by omega) (by omega)
      · intro h j hlo hhi
        exact h j (by omega) (by omega)
    | true =>
      simp only [firstMatch, he, if_true, Option.some_ne_none, false_iff]
      intro h
      have hf := h i (by omega) (by omega)
      simp [he] at hf

/-- Retain only a rank and a single natural accumulator. Useful for the
    high-assignment sum and the marked-query mass collector. -/
def sumCursorRun (evaluate : ℕ → Option ℕ) (N : ℕ) : Option ℕ :=
  checkedCursor (fun i acc => (evaluate i).map (acc + ·)) N 0 0

theorem sumCursorRun_succ (evaluate : ℕ → Option ℕ) (N : ℕ) :
    sumCursorRun evaluate (N+1) =
      (sumCursorRun evaluate N).bind (fun acc => (evaluate N).map (acc + ·)) := by
  unfold sumCursorRun
  rw [checkedCursor_append]
  simp only [Nat.zero_add]

example : cursor (fun i a : ℕ => a+i) 5 0 0 = 10 := by decide
example : hashCursorRun (fun (_ : ℕ) => some 7) id 4 = some (0,7) := by decide
example : hashCursorRun (fun i : ℕ => if i=2 then none else some i) id 4 = none := by decide
example : firstMatch (fun i => i == 3) 10 0 = some 3 := by decide
example : firstMatch (fun _ => false) 0 0 = none := by decide
example : sumCursorRun (fun i => some (i+1)) 4 = some 10 := by decide

#print axioms cursor_append
#print axioms checkedCursor_append
#print axioms headCursorRun_eq
#print axioms hashCursorRun_eq
#print axioms firstMatch_none_iff
#print axioms sumCursorRun_succ

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamStreaming
