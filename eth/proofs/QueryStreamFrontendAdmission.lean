import QueryStreamConstructivePreparation

/-! A finite, checked admission boundary for the actual query constructor.
The scope check ranges over the emitted list, never over all assignments. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFrontendAdmission

open SAT SqrtLog LeafQueryFrontend QueryStreamConstructivePreparation

def scopesFit (q : Query) : Bool :=
  q.scopeRows.all (fun row => row.all
    (fun v => decide (v < BinaryArithmetic.toNat q.ambient)))

theorem scopesFit_iff (q : Query) :
    scopesFit q = true ↔
      ∀ row ∈ q.scopeRows, ∀ v ∈ row, v < BinaryArithmetic.toNat q.ambient := by
  simp [scopesFit, List.all_eq_true]

/-- This check is independent of the ring, packing, and numerical evaluator. -/
def checkedQueryRun {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    Option {q : Query // q.Valid} :=
  let q := queryRun source rows mark
  if hn : 0 < n then
    if hw : 3*q.clauses.length ≤ 2^q.width.length then
      if hs : scopesFit q = true then
        some ⟨q, by
          refine ⟨?_, ?_, ?_, hw, ?_, ?_, (scopesFit_iff q).mp hs⟩
          · simp [q, queryRun]
          · simpa [q, queryRun_ambient] using hn
          · intro i
            simp [q, queryRun, clauseWords, List.getElem_map]
          · intro i hi
            cases mark with
            | none => simp [q, queryRun] at hi
            | some j =>
              have hj : j = i := Option.some.inj (by simpa [q, queryRun] using hi)
              subst i
              rfl
          · exact queryRun_clauseCount source rows mark⟩
      else none
    else none
  else none

theorem checkedQueryRun_preserves {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length))
    (out : {q : Query // q.Valid})
    (h : checkedQueryRun source rows mark = some out) :
    out.val = queryRun source rows mark := by
  unfold checkedQueryRun at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact congrArg Subtype.val (Option.some.inj h).symm

/-- Only admitted queries reach the original numeric dispatch. -/
def checkedPrepareRun {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) (k : ℕ) :
    Option ({q : Query // q.Valid} × PreparedQuery) := do
  let q ← checkedQueryRun source rows mark
  pure (q, prepareRun q.val k)

theorem checkedPrepareRun_preserves {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) (k : ℕ)
    (out : {q : Query // q.Valid} × PreparedQuery)
    (h : checkedPrepareRun source rows mark k = some out) :
    out.1.val = queryRun source rows mark ∧ out.2 = prepareRun out.1.val k := by
  unfold checkedPrepareRun at h
  cases he : checkedQueryRun source rows mark with
  | none => simp [he] at h
  | some q =>
    simp [he] at h
    subst out
    exact ⟨checkedQueryRun_preserves source rows mark q he, rfl⟩

#print axioms scopesFit_iff
#print axioms checkedQueryRun_preserves
#print axioms checkedPrepareRun_preserves

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFrontendAdmission
