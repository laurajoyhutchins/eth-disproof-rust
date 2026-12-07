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

/-- All encoded literal IDs of the constructed query are bounded by its
    actual ambient variable count. No source-supplied bound is required. -/
theorem queryRun_codes_lt {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    ∀ i, ∀ c ∈ (queryRun source rows mark).codes i, c < 2*n := by
  intro i c hc
  have hi : i.val < source.length :=
    Nat.lt_of_lt_of_eq i.isLt (clauseWords_length source)
  have he : (queryRun source rows mark).codes i =
      (source[i.val]'hi).map Encoding.literalCode := by
    unfold queryRun clauseCodes
    exact List.getElem_map (List.map Encoding.literalCode)
  rw [he] at hc
  obtain ⟨lit, _, rfl⟩ := List.mem_map.mp hc
  exact Encoding.literalCode_lt lit

theorem queryRun_width_sufficient {n : ℕ}
    (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    3*(queryRun source rows mark).clauses.length ≤
      2^(queryRun source rows mark).width.length := by
  simp only [queryRun, clauseWords_length, List.length_replicate]
  exact (Nat.le_of_lt (Nat.lt_size_self (3*source.length))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The raw hashed scopes and the optional marked scope originate in
    actual encoded literals. This uses the original raw-scope provenance
    lemmas, rather than a checked-but-unproved assumption about the table. -/
theorem queryRun_scopesFit {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    scopesFit (queryRun source rows mark) = true := by
  let q := queryRun source rows mark
  have hc := queryRun_codes_lt source rows mark
  apply (scopesFit_iff q).mpr
  intro row hr v hv
  rw [queryRun_ambient source rows mark]
  change row ∈ (q.rows.map (fun terms => HashScopeProgram.scope
    (HashScopeProgram.FromTuple.interpretedTerms (clauses := q.clauses) 1 0 q.codes terms)) ++
      q.mark.toList.map (fun i => HashScopeProgram.Marked.markedScope (q.codes i))) at hr
  rcases List.mem_append.mp hr with hh | hm
  · obtain ⟨terms, _, rfl⟩ := List.mem_map.mp hh
    obtain ⟨term, _, c, hc', rfl⟩ :=
      (HashScopeProgram.FromTuple.mem_interpreted_scope 1 0 q.codes terms v).mp hv
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [Nat.mul_comm] using hc term.1 c hc')
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨c, hc', he⟩ := (SubexpScopeProducer.mem_scope [true] (q.codes i) v).mp hv
    have he' : c/2 = v := by simpa [BinaryArithmetic.toNat, BinaryArithmetic.bitVal] using he
    rw [← he']
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [Nat.mul_comm] using hc i c hc')

/-- Every positive-ambient typed input reaches the checked query constructor;
    there are no remaining width or scope admission premises. -/
theorem checkedQueryRun_complete {n : ℕ} (hn : 0 < n)
    (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    ∃ out, checkedQueryRun source rows mark = some out := by
  unfold checkedQueryRun
  dsimp only
  rw [dif_pos hn, dif_pos (queryRun_width_sufficient source rows mark),
    dif_pos (queryRun_scopesFit source rows mark)]
  exact ⟨_,rfl⟩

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

theorem checkedPrepareRun_complete {n : ℕ} (hn : 0 < n)
    (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) (k : ℕ) :
    ∃ out, checkedPrepareRun source rows mark k = some out := by
  obtain ⟨q,hq⟩ := checkedQueryRun_complete hn source rows mark
  exact ⟨(q,prepareRun q.val k), by simp [checkedPrepareRun,hq]⟩

#print axioms queryRun_codes_lt
#print axioms queryRun_width_sufficient
#print axioms queryRun_scopesFit
#print axioms checkedQueryRun_complete
#print axioms checkedPrepareRun_complete
#print axioms scopesFit_iff
#print axioms checkedQueryRun_preserves
#print axioms checkedPrepareRun_preserves

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFrontendAdmission
