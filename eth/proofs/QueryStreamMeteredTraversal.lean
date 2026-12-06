import QueryStreamStreamingTuples

/-! Counters are updated on the same execution path as the encoded result.
They count actual logical events, not elapsed time, allocations or bit
operations. The projection proof is independent of the size of the codes. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMetered

open QueryStreamStreaming QueryStreamStreamingTuples
open SignatureTupleDFS SignatureTupleTraversal
open scoped BigOperators

structure Stats where
  candidates : ℕ := 0
  comparisons : ℕ := 0
  leaves : ℕ := 0
  additions : ℕ := 0
  exhausted : ℕ := 0
  maxCodeSlots : ℕ := 0
  deriving DecidableEq, Repr

def Stats.merge (a b : Stats) : Stats :=
  ⟨a.candidates+b.candidates, a.comparisons+b.comparisons,
    a.leaves+b.leaves, a.additions+b.additions, a.exhausted+b.exhausted,
    max a.maxCodeSlots b.maxCodeSlots⟩

/-- Tail-position cursor carrying an actual result and its event counters. -/
def meteredCursor {A : Type*} (step : ℕ → A → A × Stats) :
    ℕ → ℕ → A → Stats → A × Stats
  | 0, _, acc, stats => (acc,stats)
  | k+1, i, acc, stats =>
    let next := step i acc
    meteredCursor step k (i+1) next.1 (stats.merge next.2)

theorem meteredCursor_value {A : Type*} (step : ℕ → A → A × Stats)
    (k i : ℕ) (acc : A) (stats : Stats) :
    (meteredCursor step k i acc stats).1 =
      cursor (fun j a => (step j a).1) k i acc := by
  induction k generalizing i acc stats with
  | zero => rfl
  | succ k ih =>
    simp only [meteredCursor,cursor]
    exact ih _ _ _

/-- A comparison is charged exactly when the predicate is evaluated.
    In particular, a duplicate found early does not charge the skipped suffix. -/
def probeRun (matchKey : ℕ → Bool) : ℕ → ℕ → ℕ → Option ℕ × ℕ
  | 0, _, seen => (none,seen)
  | k+1, i, seen =>
    if matchKey i then (some i,seen+1) else probeRun matchKey k (i+1) (seen+1)

theorem probeRun_value (matchKey : ℕ → Bool) (k i seen : ℕ) :
    (probeRun matchKey k i seen).1 = firstMatch matchKey k i := by
  induction k generalizing i seen with
  | zero => rfl
  | succ k ih =>
    simp only [probeRun,firstMatch]
    split_ifs
    · rfl
    · exact ih _ _

theorem probeRun_bound (matchKey : ℕ → Bool) (k i seen : ℕ) :
    (probeRun matchKey k i seen).2 ≤ seen+k := by
  induction k generalizing i seen with
  | zero => simp [probeRun]
  | succ k ih =>
    simp only [probeRun]
    split_ifs
    · omega
    · have h := ih (i+1) (seen+1)
      omega

variable {N : ℕ → ℕ} {κ : ℕ → Type*} [∀ d, DecidableEq (κ d)]

/-- Evaluate the current full key once and measure the actual predecessor
    comparisons. Return the same Boolean as the unmetered gate. -/
def freshCounted (key : (d : ℕ) → Fin (N d) → κ d)
    (depth : ℕ) (i : Fin (N depth)) : Bool × ℕ :=
  let target := key depth i
  let probe := probeRun (fun j => if hj : j < N depth then
    decide (key depth ⟨j,hj⟩ = target) else false) i.val 0 0
  (decide (probe.1 = none),probe.2)

theorem freshCounted_value (key : (d : ℕ) → Fin (N d) → κ d)
    (depth : ℕ) (i : Fin (N depth)) :
    (freshCounted key depth i).1 = freshRun key depth i := by
  unfold freshCounted freshRun
  rw [probeRun_value]

theorem freshCounted_bound (key : (d : ℕ) → Fin (N d) → κ d)
    (depth : ℕ) (i : Fin (N depth)) :
    (freshCounted key depth i).2 ≤ i.val := by
  unfold freshCounted
  exact (probeRun_bound _ _ _ _).trans_eq (Nat.zero_add _)

section Tuple

variable {C : Type*}

/-- Measure the logical size of one code by a caller-supplied representation
    function. Its maximum is NOT the total simultaneously live workspace.
    The value callback itself may return additional measured work. -/
def countedSubtree (key : (d : ℕ) → Fin (N d) → κ d) (levels : ℕ)
    (zero : C) (add : C → C → C) (slots : C → ℕ)
    (leaf : Prefix (Representatives key) levels → C × Stats) :
    (remaining depth : ℕ) → depth + remaining = levels →
      Prefix (Representatives key) depth → C × Stats := by
  intro remaining
  induction remaining with
  | zero =>
    intro depth h ancestors
    have he : depth = levels := by omega
    let out := leaf (he ▸ ancestors)
    exact (out.1,out.2.merge {leaves := 1, maxCodeSlots := slots out.1})
  | succ remaining ih =>
    intro depth h ancestors
    exact meteredCursor (fun rank acc =>
      if hr : rank < N depth then
        let i : Fin (N depth) := ⟨rank,hr⟩
        let probe := freshCounted key depth i
        let child :=
          if hf : probe.1 = true then
            ih (depth+1) (by omega) (Fin.snoc ancestors
              ⟨i,(freshRun_iff key depth i).mp
                ((freshCounted_value key depth i).symm.trans hf)⟩)
          else (zero,{})
        let value := add acc child.1
        (value,child.2.merge
          {candidates := 1, comparisons := probe.2, additions := 1,
           maxCodeSlots := max (slots child.1) (slots value)})
      else (acc,{})) (N depth) 0 zero
      {exhausted := 1, maxCodeSlots := slots zero}

/-- Same candidate, predecessor and leaf traversal; counters accompany
    the returned code. No separate traversal is performed to obtain them. -/
def countedTupleRun (key : (d : ℕ) → Fin (N d) → κ d) (levels : ℕ)
    (zero : C) (add : C → C → C) (slots : C → ℕ)
    (leaf : Prefix (Representatives key) levels → C × Stats) : C × Stats :=
  countedSubtree key levels zero add slots leaf levels 0 (by omega) (fun i => Fin.elim0 i)

end Tuple

-- These fixtures check the actual counted return value, including all
-- rejected candidates, early duplicate matches and the zero-level leaf.
def testKey (_ : ℕ) (i : Fin 4) : ℕ := i.val % 2

def testRun (levels : ℕ) : ℕ × Stats :=
  countedTupleRun testKey levels 0 (·+·) (fun _ => 1) (fun _ => (3,{}))

example : (testRun 0).1 = 3 := by decide
example : (testRun 0).2.leaves = 1 := by decide
example : (testRun 2).1 = 12 := by decide
example : (testRun 2).2.candidates = 12 := by decide
example : (testRun 2).2.comparisons = 12 := by decide
example : (testRun 2).2.leaves = 4 := by decide
example : (testRun 2).2.additions = 12 := by decide
example : (testRun 2).2.exhausted = 3 := by decide
example : (probeRun (fun i => i == 2) 10 0 0) = (some 2,3) := by decide
example : (probeRun (fun _ => false) 10 0 0) = (none,10) := by decide

#print axioms meteredCursor_value
#print axioms probeRun_value
#print axioms probeRun_bound
#print axioms freshCounted_value
#print axioms freshCounted_bound

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMetered
