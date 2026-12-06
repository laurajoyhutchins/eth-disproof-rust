import QueryStreamCodeSearch
import QueryStreamHashIntegration

/-! Compose the actual sparse-code witness search with the checked greedy
history. The only remaining semantic service here is the marked query.
The unmarked count and the raw-row frontend are separate integration
obligations. No exhaustive assignment evaluator enters this producer. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamHashPreparation

open SqrtLog HashSelect LeafProgram QueryStreamCodeSearch QueryStreamHashIntegration
open scoped BigOperators

def hashRun (n m B : ℕ)
    (marked : List (List Bool) → Fin m → Option ℕ) : Option (List (List Bool)) := do
  let code ← initialCodeRun m B
  selectFromCodeRun n code.shifts code.matrix marked

theorem hashRun_zero {n m B : ℕ} (clauses : Fin m → SAT.Clause (Fin n))
    (hm : 0 < m) (hB : 0 < B)
    (marked : List (List Bool) → Fin m → Option ℕ)
    (hmarked : ∀ rows e, marked rows e =
      some (markedCount (HashGreedyCNF.rowAccept clauses) rows
        (fun i x => !(clauses i).eval x) e)) :
    ∃ rows, hashRun n m B marked = some rows ∧
      mass (HashGreedyCNF.rowAccept clauses) (HashInput.violationWeight clauses) rows = 0 := by
  obtain ⟨code,hcode⟩ := initialCodeRun_complete hm hB
  obtain ⟨rows,hr,hz⟩ := selectFromCodeRun_zero clauses hm hB
    code.shifts code.matrix code.graphGood code.localGood marked hmarked
  exact ⟨rows, by simp [hashRun,hcode,hr], hz⟩

/-- The actual chosen hash history accepts precisely the satisfying
    assignments once the marked service has discharged its contract. -/
theorem hashRun_complete {n m B : ℕ} (clauses : Fin m → SAT.Clause (Fin n))
    (hm : 0 < m) (hB : 0 < B)
    (marked : List (List Bool) → Fin m → Option ℕ)
    (hmarked : ∀ rows e, marked rows e =
      some (markedCount (HashGreedyCNF.rowAccept clauses) rows
        (fun i x => !(clauses i).eval x) e)) :
    ∃ rows, hashRun n m B marked = some rows ∧
      ∀ x, accepts (HashGreedyCNF.rowAccept clauses) rows x = true ↔
        ∀ e, (clauses e).eval x = true := by
  obtain ⟨rows,hr,hz⟩ := hashRun_zero clauses hm hB marked hmarked
  refine ⟨rows,hr,?_⟩
  intro x
  rw [HashGreedyCNF.accepts_decode]
  rw [HashGreedyCNF.mass_decode] at hz
  exact HashSelect.cnf_mass_zero_iff clauses (rows.map (HashGreedyCNF.decode m)) hz x

/-- Keep raw slot multiplicities and order, using the original executable
    payload decoder. A zero clause count must take the separate trivial case. -/
def rawRows {m : ℕ} (hm : 0 < m) (rows : List (List Bool)) :
    HashScopeProgram.RawTable.Rows m :=
  rows.map (LeafScopeResourceBounds.rawDecode m (HashCandidates.digitWidth m) hm)

/-- Apply the original raw-row serializer to the exact decoded initial code.
    This concerns the actual retained records, not a lossy field-support map. -/
theorem rawRows_initial {m B : ℕ} (hm : 0 < m) (code : InitialCode m B) :
    rawRows hm (initialRun code.shifts code.matrix) =
      CodeRowsProgram.serializedRows m code.shifts code.matrix := by
  rw [initialRun_eq]
  exact HashGreedyCode.initial_raw hm code.shifts code.matrix

#print axioms hashRun_zero
#print axioms hashRun_complete
#print axioms rawRows_initial

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamHashPreparation
