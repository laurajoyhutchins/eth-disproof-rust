import QueryStreamSignedIntegration
import QueryStreamConstructiveRecovery
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryEmittedSourceTarget

/-! Connect numerical signed contraction to the original shifted source
polynomial, then pass finite coefficient arrays to the qualified recovery.
All target polynomial equalities are proof-side only. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamNodeJetIntegration

open scoped BigOperators
open OAI SqrtLog LeafProgram NodeConcrete Polynomial
open SubexpLiftRing SubexpQuarticRing SubexpSymbolicCost
open SignatureTupleSource QueryStreamConstructiveLeaf
open QueryStreamSignedIntegration QueryStreamConstructiveRecovery

set_option maxHeartbeats 2000000

/-- The signed numerical contraction produces exactly the Taylor jet at
    the original node. Factor coverage and physical source alignment remain
    explicit, and no numerical coefficient is supplied by the certificate. -/
theorem producedNodeJet_correct (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (hu : q.u = q.p.t)
    (howner : ∀ i, (q.ps.get i).1 = (owner i).val)
    (hhead : ∀ i t, (q.packing.label i).head t = head t (owner i))
    (htheta : q.p.ops.decode q.theta =
      q.p.model.node q.p.t s.input.Q q.p.ht q.p.hfield s.input.node)
    (ids : List ℕ) (hn : ids.Nodup)
    (hh : ∀ id < (AssignmentConcrete.weightedHashes q).length, id ∈ ids)
    (hm : q.marked = true → (AssignmentConcrete.weightedHashes q).length ∈ ids)
    (color : ℕ → Fin s.input.r)
    (hids : ∀ g : Fin s.input.r,
      QueryVisitorHead.factorIds s.input g = ids.filter (fun f => color f = g))
    (hslot : ∀ f ∈ ids, ∀ j (hj : (j, s.input.n + f) ∈ q.ps),
      (q.packing.label (planIndex q.ps s.input.n f j hj)).slot 0 s.input.node = color f)
    (hhash : ∀ id ∈ ids, ∀ hi : id < (AssignmentConcrete.weightedHashes q).length,
      ∀ w ∈ (AssignmentConcrete.weightedHashes q)[id], ∀ l ∈ w.literals,
        l.variable ∉ H → (l.variable.val, s.input.n + id) ∈ q.ps)
    (hmark : q.marked = true → (AssignmentConcrete.weightedHashes q).length ∈ ids →
      ∀ l ∈ q.markedClause, l.variable ∉ H →
        (l.variable.val, s.input.n + (AssignmentConcrete.weightedHashes q).length) ∈ q.ps) :
    decodeArray q.p.ops.decode (producedSignedRun s q H high owner head facts) =
      Truncated.ofPolynomial q.J ((specTarget q H high).comp
        (X + C (q.p.ops.decode q.theta))) := by
  calc
    _ = _ := producedSignedRun_correct s q H high owner head facts hu
    _ = _ := QueryPairEvaluation.signed_sum_free s q H high owner head facts
    _ = _ := QueryEmittedSourceTarget.signed_target s q H high owner head facts
      hu howner hhead htheta ids hn hh hm color hids hslot hhash hmark

/-- Assemble generated node jets by their original index and recover the
    constant coefficient. The node evaluator is an executable input, not a
    supplied array of semantic polynomial coefficients. -/
def recoverNodesRun (t : ℕ) {d Q J : ℕ} (hd : 0 < d)
    (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (nodeRun : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d) : ℕ :=
  recoverCountRun t hd a M cache nodeRun

/-- Exact count recovery when all actual numerical node outputs have the
    common target polynomial's shifted truncated values. This isolates the
    remaining cross-node source preparation and target invariance obligations. -/
theorem recoverNodesRun_correct (t : ℕ) (ht : 0 < t) {d Q J : ℕ} [NeZero Q]
    (hd : 0 < d) (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t) (hQ : Q < 3^d) (hJ : 0 < J)
    (nodeRun : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d)
    (target : Polynomial (a.O t)) (hdegree : target.natDegree < Q*J)
    (hnode : ∀ i, decodeArray
      (SqrtLog.RingProgram.modelRing t ht hd a M cache).decode (nodeRun i) =
      Truncated.ofPolynomial J (target.comp (X + C
        ((SqrtLog.RingProgram.modelRing t ht hd a M cache).decode (nodesRun t d Q i)))))
    (count multiplicity ambient : ℕ) (hcount : count ≤ multiplicity*2^ambient)
    (hlarge : multiplicity*2^ambient < 3^t) (hconstant : target.eval 0 = (count : a.O t)) :
    recoverNodesRun t hd a M cache nodeRun = count := by
  let ops := SqrtLog.RingProgram.modelRing t ht hd a M cache
  have hjets := orderedJets_hasJets ops (nodesRun t d Q) nodeRun target
    (fun i z => by
      have hz := congrArg (fun v : Truncated (a.O t) J => v.coeff z) (hnode i)
      simpa [decodeArray, Truncated.ofPolynomial] using hz)
  exact recoverCountRun_correct t ht hd a M cache hQ hJ nodeRun target hdegree hjets
    count multiplicity ambient hcount hlarge hconstant

#print axioms producedNodeJet_correct
#print axioms recoverNodesRun_correct

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamNodeJetIntegration
