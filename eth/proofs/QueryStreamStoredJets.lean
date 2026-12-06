import QueryStreamConstructiveRecovery

/-! Numerical node evaluation and Hermite recovery are separated by an
explicit finite table. Each generated node's jet is evaluated before
reconstruction; the latter sees only stored coefficient lists. No
semantic target or supplied answer enters the executable table builder. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamStoredJets

open OAI SqrtLog SubexpLiftRing SubexpQuarticRing Polynomial
open SubexpSymbolicCost QueryStreamConstructiveRecovery

structure JetTable (C : Type*) (Q J : ℕ) where
  rows : List.Vector (List C) Q
  rowLength : ∀ i, (rows.get i).length = J

/-- The callback returns an entire node jet. Bind it once before
    tabulating the J coordinates; the table retains Q lists of length J. -/
def buildRun {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → Fin J → C) : JetTable C Q J where
  rows := List.Vector.ofFn fun i => let jet := evaluate i; List.ofFn jet
  rowLength := by intro i; simp

theorem buildRun_rows {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → Fin J → C) :
    (buildRun evaluate).rows.get = orderedJets evaluate := by
  funext i
  simp [buildRun, orderedJets]

/-- Exact logical count of stored coefficient slots, not a byte or
    compiled-allocation bound. -/
theorem table_slots {C : Type*} {Q J : ℕ} (table : JetTable C Q J) :
    ∑ i : Fin Q, (table.rows.get i).length = Q*J := by
  simp only [table.rowLength, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Use only stored coefficient lists in the original Hermite routine. -/
def recoverTableRun (t : ℕ) {d Q J : ℕ} (hd : 0 < d)
    (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (table : JetTable (SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d) Q J) : ℕ :=
  let ops := SqrtLog.RingProgram.modelProgram t a M cache
  readCountRun t hd
    ((Reconstruction.run ops (nodesRun t d Q) (3^d) t J table.rows.get).1.headD
      ops.zeroRun.1)

theorem recoverTableRun_eq (t : ℕ) {d Q J : ℕ} (hd : 0 < d)
    (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (evaluate : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d) :
    recoverTableRun t hd a M cache (buildRun evaluate) =
      recoverCountRun t hd a M cache evaluate := by
  unfold recoverTableRun recoverCountRun recoverCodeRun
  rw [buildRun_rows]

/-- The proof obligations are precisely the original verified recovery
    premises. The new table introduces no additional numerical assumption. -/
theorem recoverGeneratedRun_correct (t : ℕ) (ht : 0 < t) {d Q J : ℕ} [NeZero Q]
    (hd : 0 < d) (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t) (hQ : Q < 3^d) (hJ : 0 < J)
    (evaluate : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d)
    (target : Polynomial (a.O t)) (hdegree : target.natDegree < Q*J)
    (hjets : Reconstruction.HasJets (SqrtLog.RingProgram.modelRing t ht hd a M cache)
      (nodesRun t d Q) J (orderedJets evaluate) target)
    (count multiplicity ambient : ℕ) (hcount : count ≤ multiplicity*2^ambient)
    (hlarge : multiplicity*2^ambient < 3^t) (hconstant : target.eval 0 = (count : a.O t)) :
    recoverTableRun t hd a M cache (buildRun evaluate) = count := by
  rw [recoverTableRun_eq]
  exact recoverCountRun_correct t ht hd a M cache hQ hJ evaluate target hdegree hjets
    count multiplicity ambient hcount hlarge hconstant

/-- Checked node generation: store each result before inspecting success.
    A refused node prevents recovery. This version checks all Q results,
    not an early-exit scheduler; Q is the original interpolation count. -/
def checkedBuildRun {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → Option (Fin J → C)) : Option (JetTable C Q J) :=
  let stored := List.Vector.ofFn fun i => (evaluate i).map List.ofFn
  if h : ∀ i, (stored.get i).isSome = true then
    some {
      rows := List.Vector.ofFn fun i => (stored.get i).get (h i)
      rowLength := by
        intro i
        simp only [List.Vector.get_ofFn]
        have hi := h i
        simp only [stored, List.Vector.get_ofFn] at hi ⊢
        cases he : evaluate i with
        | none => simp [he] at hi
        | some jet => simp [he] }
  else none

theorem checkedBuildRun_eq {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → Fin J → C) :
    checkedBuildRun (fun i => some (evaluate i)) = some (buildRun evaluate) := by
  unfold checkedBuildRun buildRun
  simp

theorem checkedBuildRun_refuses {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → Option (Fin J → C)) (i : Fin Q)
    (h : evaluate i = none) : checkedBuildRun evaluate = none := by
  unfold checkedBuildRun
  have hn : ¬ ∀ j : Fin Q,
      ((List.Vector.ofFn fun k => (evaluate k).map List.ofFn).get j).isSome = true := by
    intro he
    simpa [h] using he i
  rw [dif_neg hn]

example : (buildRun (fun i : Fin 2 => fun j : Fin 3 => i.val*10+j.val)).rows.get 1 =
    [10,11,12] := by decide
example : (buildRun (fun i : Fin 2 => fun j : Fin 3 => i.val*10+j.val)).rows.get 0 =
    [0,1,2] := by decide
example : (checkedBuildRun (Q := 2) (J := 3) (C := ℕ)
    (fun i => if i.val = 1 then none else some (fun _ => 0))).isNone = true := by decide

#print axioms buildRun_rows
#print axioms table_slots
#print axioms recoverTableRun_eq
#print axioms recoverGeneratedRun_correct
#print axioms checkedBuildRun_eq
#print axioms checkedBuildRun_refuses

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamStoredJets
