import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HighQueryLoop

/-! The high-assignment and optional-mark scheduling layer is independent of
the residual numerical node implementation. Every successful result uses
the original descending high-coordinate rank; refusal propagates unchanged. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamHighScheduling

open SqrtLog LeafProgram PreparedBranchCount LeafBranchProgram
open scoped BigOperators

/-- The actual high tuple, with precisely the original rank order. -/
def highRun {n : ℕ} (H : Finset (Fin n)) (r : Fin (2^H.card)) : H → Bool :=
  fun v => (ExecCNFTupleEnumeration.fixedBits H.card r.val).getD
    ((SqrtLog.HighIncidenceProgram.Order.highOrder H).symm v).val false

theorem highRun_eq {n : ℕ} (H : Finset (Fin n)) (r : Fin (2^H.card)) :
    highRun H r = SqrtLog.HighIncidenceProgram.Rank.highEquiv
      (SqrtLog.HighIncidenceProgram.Order.highOrder H) r := by
  funext v
  let i := (SqrtLog.HighIncidenceProgram.Order.highOrder H).symm v
  have h := SqrtLog.HighIncidenceProgram.Rank.assignment_fixedBits H.card r
  have hi := congrArg (fun xs : List Bool => xs.getD i.val false) h
  simpa [highRun, SqrtLog.HighIncidenceProgram.Rank.highEquiv,
    SqrtLog.HighIncidenceProgram.Rank.reindex,
    SqrtLog.HighIncidenceProgram.Rank.assignment, i] using hi.symm

def rankRun {n : ℕ} (H : Finset (Fin n))
    (residual : (H → Bool) → Option ℕ) (r : ℕ) : Option ℕ :=
  if hr : r < 2^H.card then residual (highRun H ⟨r,hr⟩) else none

/-- Sum only the actual residual results. A refused residual is not zero. -/
def prefixRun (evaluate : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | k+1 => do
    let acc ← prefixRun evaluate k
    let c ← evaluate k
    pure (acc+c)

theorem prefixRun_eq (evaluate : ℕ → Option ℕ) (value : ℕ → ℕ) (k : ℕ)
    (h : ∀ r < k, evaluate r = some (value r)) :
    prefixRun evaluate k = some (rankSum value 0 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixRun, ih (fun r hr => h r (by omega)), h k (by omega)]
    change some (rankSum value 0 k + value k) = _
    rw [HighQueryLoop.rank_prefix_succ]

def fullRun {n : ℕ} (H : Finset (Fin n))
    (residual : (H → Bool) → Option ℕ) : Option ℕ :=
  prefixRun (rankRun H residual) (2^H.card)

theorem fullRun_correct {n : ℕ} (H : Finset (Fin n))
    (hashes : List (SparseRow (Fin n) (ZMod 3))) (marked : Bool)
    (clause : List (SAT.Literal (Fin n))) (residual : (H → Bool) → Option ℕ)
    (h : ∀ a, residual a = some
      (NodeSemantics.ternaryFixedHighCount H a hashes marked clause)) :
    fullRun H residual = some (fullCount hashes marked clause) := by
  unfold fullRun
  rw [prefixRun_eq (rankRun H residual) (rankValue H hashes marked clause)
    (2^H.card)]
  · rw [rankSum_fullCount]
  · intro r hr
    simp only [rankRun, dif_pos hr, rankValue, highRun_eq]
    exact h _

/-- Both the marked score and the final unmarked query share this same
    finite high-assignment scheduler. The lower-level service is explicitly
    parameterized by the optional clause index, never by a supplied count. -/
def optionalMarkRun {n m : ℕ}
    (highSet : Option (Fin m) → Finset (Fin n))
    (residual : (mark : Option (Fin m)) → (highSet mark → Bool) → Option ℕ)
    (mark : Option (Fin m)) : Option ℕ :=
  fullRun (highSet mark) (residual mark)

theorem optionalMarkRun_correct {n m : ℕ}
    (highSet : Option (Fin m) → Finset (Fin n))
    (hashes : List (SparseRow (Fin n) (ZMod 3)))
    (clauses : Fin m → List (SAT.Literal (Fin n)))
    (residual : (mark : Option (Fin m)) → (highSet mark → Bool) → Option ℕ)
    (h : ∀ mark a, residual mark a = some
      (NodeSemantics.ternaryFixedHighCount (highSet mark) a hashes mark.isSome
        (mark.elim [] clauses))) (mark : Option (Fin m)) :
    optionalMarkRun highSet residual mark =
      some (fullCount hashes mark.isSome (mark.elim [] clauses)) :=
  fullRun_correct (highSet mark) hashes mark.isSome (mark.elim [] clauses)
    (residual mark) (h mark)

example : prefixRun (fun i => some (i+1)) 4 = some 10 := by decide
example : prefixRun (fun i => if i=2 then none else some 1) 4 = none := by decide
example : prefixRun (fun _ => none) 0 = some 0 := by decide

#print axioms prefixRun_eq
#print axioms fullRun_correct
#print axioms optionalMarkRun_correct

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamHighScheduling
