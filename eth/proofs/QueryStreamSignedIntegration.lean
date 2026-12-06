import QueryStreamConstructivePairs
import QueryStreamConstructiveSignatures
import QueryStreamConstructiveLeaf
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryPairEvaluation

/-! Numerical composition of the pinned attained-tuple and signed-pair
traversals. The represented ring is used only in the correctness proof. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamSignedIntegration

open scoped BigOperators
open SqrtLog LeafProgram SubexpSymbolicCost
open SignatureTupleSource SignatureTupleDFS SignatureTupleTraversal
open QueryStreamConstructivePairs QueryStreamConstructiveSignatures
open QueryStreamConstructiveLeaf

-- Proof elaboration only; this is not a runtime fuel parameter.
set_option maxHeartbeats 12000000

/-- Lift the already qualified physical ring operations to the entire Taylor
    array, so one pair traversal computes all coefficients together. -/
def producedPairRun (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (E U : Finset (Fin (s.input.n-H.card))) :=
  let ops := truncProgram
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache) q.J
  codedTupleRun s.key s.input.r ops.zeroRun.1 (fun a b => (ops.addRun a b).1)
    (fun ancestors => (producedLeafRun s q H
      (E.image (fun i => (HighIncidenceProgram.freeOrder H i).val))
      (U.image (fun i => (HighIncidenceProgram.freeOrder H i).val))
      high owner head facts (fun g => (ancestors g).val)).1)

theorem producedPairRun_correct (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (hu : q.u = q.p.t) (E U : Finset (Fin (s.input.n-H.card))) :
    decodeArray q.p.ops.decode (producedPairRun s q H high owner head facts E U) =
      QueryPairEvaluation.pairValue s q H high owner head facts E U := by
  let ops := representedTrunc q.p.ops q.J
  let E' := E.image (fun i => (HighIncidenceProgram.freeOrder H i).val)
  let U' := U.image (fun i => (HighIncidenceProgram.freeOrder H i).val)
  let leaf := fun ancestors : Prefix (Representatives s.key) s.input.r =>
    (producedLeafRun s q H E' U' high owner head facts
      (fun g => (ancestors g).val)).1
  have hleaf (ancestors : Prefix (Representatives s.key) s.input.r) :
      ops.decode (leaf ancestors) =
        SignatureTupleRun.emittedValue s q H E' U' high owner head facts ancestors := by
    change decodeArray q.p.ops.decode (leaf ancestors) = _
    exact producedLeafRun_correct s q H E' U' high owner head facts hu ancestors
  have hsum := codedTupleRun_decode s.key s.input.r ops.zeroRun.1
    (fun a b => (ops.addRun a b).1) ops.decode ops.zero_correct ops.add_correct leaf
  -- Compose typed equalities rather than asking the elaborator to infer
  -- the intermediate type of an anonymous calc step over the source record.
  change ops.decode (codedTupleRun s.key s.input.r ops.zeroRun.1
    (fun a b => (ops.addRun a b).1) leaf) = _
  refine hsum.trans ?_
  unfold QueryPairEvaluation.pairValue SignatureTupleRun.tupleTotal
  apply Finset.sum_congr
  · ext ancestors
    simp only [Finset.mem_univ]
  · intro ancestors _
    exact hleaf ancestors

/-- All actual free-coordinate support pairs, with the original sign, share
    the same full-array accumulator. No scalar coefficient traversal is repeated. -/
def producedSignedRun (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head) :=
  codedPairRun (truncProgram
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache) q.J)
    (s.input.n-H.card) q.J (fun word =>
      producedPairRun s q H high owner head facts
        (QueryPairEvaluation.outer (s.input.n-H.card) word)
        (QueryPairEvaluation.inner (s.input.n-H.card) word))

private theorem signExponent {n : ℕ} (E U : Finset (Fin n)) (hU : U ⊆ E) :
    (DifferencePairs.encodePair E U).countP (fun x => x == some false) =
      E.card - U.card := by
  rw [DifferencePairs.encodePair, DifferencePairs.countP_ofFn]
  have hp (i : Fin n) :
      (if (if i ∈ E then some (decide (i ∈ U)) else none) == some false
        then 1 else 0 : ℕ) = (if i ∈ E \ U then 1 else 0 : ℕ) := by
    by_cases hi : i ∈ E <;> by_cases hj : i ∈ U <;> simp [hi, hj]
  simp_rw [hp]
  rw [← Finset.card_sdiff_of_subset hU]
  simp
  all_goals
    apply congrArg Finset.card
    ext i
    simp

theorem producedSignedRun_correct (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (hu : q.u = q.p.t) :
    decodeArray q.p.ops.decode (producedSignedRun s q H high owner head facts) =
      ∑ pair ∈ BooleanDifferences.pairFamily (s.input.n-H.card) q.J,
        (-1)^(pair.1.card-pair.2.card) *
          QueryPairEvaluation.pairValue s q H high owner head facts pair.1 pair.2 := by
  let ops := representedTrunc q.p.ops q.J
  let coefficient : List (Option Bool) → Fin q.J → _ := fun word =>
    producedPairRun s q H high owner head facts
      (QueryPairEvaluation.outer (s.input.n-H.card) word)
      (QueryPairEvaluation.inner (s.input.n-H.card) word)
  have hcontract := codedPairRun_correct ops (s.input.n-H.card) q.J coefficient
  unfold producedSignedRun
  calc
    _ = ∑ pair ∈ BooleanDifferences.pairFamily (s.input.n-H.card) q.J,
        (-1)^(DifferencePairs.encodePair pair.1 pair.2).countP
          (fun x => x == some false) *
          decodeArray q.p.ops.decode (producedPairRun s q H high owner head facts
            (QueryPairEvaluation.outer _ (DifferencePairs.encodePair pair.1 pair.2))
            (QueryPairEvaluation.inner _ (DifferencePairs.encodePair pair.1 pair.2))) :=
      hcontract
    _ = _ := by
      apply Finset.sum_congr rfl
      intro pair hp
      have hU := (BooleanDifferences.mem_pairFamily.mp hp).2
      obtain ⟨he,hi⟩ := QueryPairEvaluation.decoded_encode pair.1 pair.2 hU
      rw [signExponent pair.1 pair.2 hU, he, hi,
        producedPairRun_correct s q H high owner head facts hu]

#print axioms producedPairRun_correct
#print axioms producedSignedRun_correct

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamSignedIntegration
