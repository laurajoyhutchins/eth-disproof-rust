import QueryStreamStoredJets

/-! Retain each generated node jet and its evaluator receipt together before
Hermite recovery. Receipt summation does not call the evaluator again.
Logical node slots are not a proof about native callback invocation or live bytes. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMeteredNodes

open QueryStreamStoredJets
open scoped BigOperators

structure StoredNodes (C : Type*) (Q J : ℕ) where
  jets : JetTable C Q J
  costs : List.Vector ℕ Q

def buildMeteredRun {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → (Fin J → C) × ℕ) : StoredNodes C Q J :=
  let stored := List.Vector.ofFn fun i =>
    let out := evaluate i
    (List.ofFn out.1,out.2)
  {
    jets := {
      rows := List.Vector.ofFn fun i => (stored.get i).1
      rowLength := by
        intro i
        simp [stored] }
    costs := List.Vector.ofFn fun i => (stored.get i).2
  }

theorem buildMeteredRun_rows {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → (Fin J → C) × ℕ) :
    (buildMeteredRun evaluate).jets.rows.get =
      (buildRun (fun i => (evaluate i).1)).rows.get := by
  funext i
  simp [buildMeteredRun,buildRun]

theorem buildMeteredRun_cost {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → (Fin J → C) × ℕ) (i : Fin Q) :
    (buildMeteredRun evaluate).costs.get i = (evaluate i).2 := by
  simp [buildMeteredRun]

def nodeVisits {C : Type*} {Q J : ℕ} (nodes : StoredNodes C Q J) : ℕ :=
  nodes.costs.toList.length

def evaluationCost {C : Type*} {Q J : ℕ} (nodes : StoredNodes C Q J) : ℕ :=
  nodes.costs.toList.sum

theorem nodeVisits_eq {C : Type*} {Q J : ℕ} (nodes : StoredNodes C Q J) :
    nodeVisits nodes = Q := by
  simp [nodeVisits]

theorem evaluationCost_eq {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → (Fin J → C) × ℕ) :
    evaluationCost (buildMeteredRun evaluate) = ∑ i : Fin Q, (evaluate i).2 := by
  simp [evaluationCost,buildMeteredRun,List.Vector.toList_ofFn,List.sum_ofFn]

theorem evaluationCost_bound {C : Type*} {Q J : ℕ}
    (evaluate : Fin Q → (Fin J → C) × ℕ) (B : ℕ)
    (h : ∀ i, (evaluate i).2 ≤ B) :
    evaluationCost (buildMeteredRun evaluate) ≤ Q*B := by
  rw [evaluationCost_eq]
  calc
    _ ≤ ∑ _i : Fin Q, B := Finset.sum_le_sum (fun i _ => h i)
    _ = Q*B := by simp

def fixture := buildMeteredRun
  (fun i : Fin 3 => ((fun j : Fin 2 => i.val*10+j.val),i.val+1))

example : nodeVisits fixture = 3 := by decide
example : evaluationCost fixture = 6 := by decide
example : fixture.jets.rows.get 2 = [20,21] := by decide

#print axioms buildMeteredRun_rows
#print axioms buildMeteredRun_cost
#print axioms nodeVisits_eq
#print axioms evaluationCost_eq
#print axioms evaluationCost_bound

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMeteredNodes
