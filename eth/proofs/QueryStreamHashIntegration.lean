import QueryStreamConstructiveHash
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HashGreedyCode
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramMarked

/-! Connect the actual initial sparse code and marked-query score collector
to the existing checked greedy history. No numerical evaluator is imported. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamHashIntegration

open SqrtLog HashSelect LeafProgram QueryStreamConstructiveHash
open scoped BigOperators

def sumRun {E : Type*} (evaluate : E → Option ℕ) : List E → Option ℕ
  | [] => some 0
  | e :: es => do
    let c ← evaluate e
    let tail ← sumRun evaluate es
    pure (c + tail)

theorem sumRun_eq {E : Type*} (evaluate : E → Option ℕ) (value : E → ℕ)
    (es : List E) (h : ∀ e ∈ es, evaluate e = some (value e)) :
    sumRun evaluate es = some (es.map value).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [sumRun, h e (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Exactly one marked query per actual clause index, with duplicates retained.
    A refusal in any marked query propagates to the entire candidate. -/
def massRun (m : ℕ) (marked : List (List Bool) → Fin m → Option ℕ)
    (rows : List (List Bool)) : Option ℕ :=
  sumRun (marked rows) (List.finRange m)

theorem massRun_correct {n m : ℕ} (clauses : Fin m → SAT.Clause (Fin n))
    (marked : List (List Bool) → Fin m → Option ℕ) (rows : List (List Bool))
    (h : ∀ e, marked rows e =
      some (markedCount (HashGreedyCNF.rowAccept clauses) rows
        (fun i x => !(clauses i).eval x) e)) :
    massRun m marked rows =
      some (mass (HashGreedyCNF.rowAccept clauses) (HashInput.violationWeight clauses) rows) := by
  unfold massRun
  rw [sumRun_eq _ _ _ (fun e _ => h e)]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  exact congrArg some (sum_marked_cnf (HashGreedyCNF.rowAccept clauses) rows clauses)

/-- Assemble the exact raw initial rows in the pinned serializer order. -/
def initialRun {m B : ℕ} (shifts : SparseCode.SuppliedShifts m B)
    (Q : SparseCode.SuppliedLocal m B) : List (List Bool) :=
  (CodeRowsProgram.serializedRows m shifts Q).map
    (fun row => (CodeRowsProgram.rowPayload (HashCandidates.digitWidth m) m row).reverse)

theorem initialRun_eq {m B : ℕ} (shifts : SparseCode.SuppliedShifts m B)
    (Q : SparseCode.SuppliedLocal m B) :
    initialRun shifts Q = HashGreedyCode.initial shifts Q := rfl

/-- Correct the empty-history interface: the starting rows are the supplied
    initial sparse code. Construction of the good code is a separate task. -/
def selectFromCodeRun {m B : ℕ} (n : ℕ)
    (shifts : SparseCode.SuppliedShifts m B) (Q : SparseCode.SuppliedLocal m B)
    (marked : List (List Bool) → Fin m → Option ℕ) : Option (List (List Bool)) :=
  if m = 0 then none
  else
    let depth := SparseCode.distanceDenom m B
    historyRun (massRun m marked) (candidateRun m depth) (lastRank m depth)
      (initialRun shifts Q) (loopCap n m)

theorem selectFromCodeRun_zero {n m B : ℕ} (clauses : Fin m → SAT.Clause (Fin n))
    (hm : 0 < m) (hB : 0 < B)
    (shifts : SparseCode.SuppliedShifts m B) (Q : SparseCode.SuppliedLocal m B)
    (hs : WalshExistence.Good (SparseCode.gapDenom m B) shifts)
    (hQ : SparseCode.HasDistance Q (SparseCode.degree m B /
      (100 * B * SparseCode.logSize m) + 1))
    (marked : List (List Bool) → Fin m → Option ℕ)
    (hmarked : ∀ rows e, marked rows e =
      some (markedCount (HashGreedyCNF.rowAccept clauses) rows
        (fun i x => !(clauses i).eval x) e)) :
    ∃ rows, selectFromCodeRun n shifts Q marked = some rows ∧
      mass (HashGreedyCNF.rowAccept clauses) (HashInput.violationWeight clauses) rows = 0 := by
  let depth := SparseCode.distanceDenom m B
  let value := mass (HashGreedyCNF.rowAccept clauses) (HashInput.violationWeight clauses)
  let initial := initialRun shifts Q
  let rows := HashGreedy.history value (candidateRun m depth) (lastRank m depth)
    initial (loopCap n m)
  refine ⟨rows, ?_, ?_⟩
  · unfold selectFromCodeRun
    rw [if_neg (Nat.ne_of_gt hm)]
    exact historyRun_eq (massRun m marked) value (candidateRun m depth)
      (lastRank m depth) initial (loopCap n m)
      (fun _ _ _ _ => massRun_correct clauses marked _ (hmarked _))
  · have hp : 0 < (3*m)^depth := pow_pos (by omega) _
    have hc : (3*m)^depth = ((3*m)^depth-1)+1 := by omega
    apply HashGreedy.history_mass_zero (HashGreedyCNF.rowAccept clauses)
      (HashInput.violationWeight clauses) value (candidateRun m depth)
      (lastRank m depth) (HashGreedyCNF.reference hc) initial n m
    · simp [SAT.Assignment]
    · simpa using HashInput.violationWeight_le clauses
    · intro _ _ _ _
      rfl
    · intro i
      exact candidateRun_covers (HashFamily.enumerate m depth (Fin.cast hc.symm i))
    · dsimp only [initial]
      rw [initialRun_eq]
      exact HashGreedyCNF.initial_coverage clauses hm hc _
        (HashGreedyCode.initial_code_distance hm hB shifts Q hs hQ)

example : sumRun (fun e : ℕ => some (e+1)) [0,1,2] = some 6 := by decide
example : sumRun (fun e : ℕ => if e=1 then none else some e) [0,1,2] = none := by decide

#print axioms massRun_correct
#print axioms initialRun_eq
#print axioms selectFromCodeRun_zero

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamHashIntegration
