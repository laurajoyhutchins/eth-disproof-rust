import QueryStreamSourceRuntime
import QueryStreamSignedIntegration
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramPreparedSpec

/-! The complete numerical leaf and pair traversal use only encoded factor
inputs. The old Factor.Spec remains a theorem-side reference, not a value
required to execute this view. The original numerical kernels are reused. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFactorRuntime

open SqrtLog LeafProgram LayoutProgram SubexpLiftRing SubexpQuarticRing
open Subexp.ConstructivePacking MulticolorTypes MomentsProgram
open HashCircuitProgram HashCircuitProgram.Native IdempotentApplyProgram.Steps
open QueryStreamConstructiveLeaf QueryStreamConstructivePairs QueryStreamConstructiveSignatures
open SignatureTupleSource SignatureTupleDFS SignatureTupleTraversal
open SubexpSymbolicCost
open scoped BigOperators

structure Runtime (r Q n d : ℕ) where
  p : QueryStreamSourceRuntime.Runtime r Q d
  hz : BinaryArithmetic.toNat p.cache.zero.val < 3^p.t
  ps : List (ℕ × ℕ)
  packing : PackingData (Fin ps.length) (UniversalType r Q 1)
  u : ℕ
  J : ℕ
  theta : DensePolynomialProgram.Coeff (baseWidth 3 p.t) d
  width : List Bool
  widthLength : width.length = baseWidth 3 p.t
  minus : RingProgram.Code (RingProgram.ScalarCode 3 p.t) d
  source : List (List (SAT.Literal (Fin n)))
  rows : List (List (Fin (HashInputProgram.Expansion.encodedClauses source).length × ZMod 3))
  code : RingProgram.Code (RingProgram.ScalarCode 3 p.t) (3*p.t)
  marked : Bool
  mark : ℕ

def ofSpec {r Q n d : ℕ} (q : Factor.Spec r Q n d) : Runtime r Q n d :=
  ⟨QueryStreamSourceRuntime.ofParameters q.p,q.p.hz,q.ps,q.packing,q.u,q.J,
    q.theta,q.width,q.widthLength,q.minus,q.source,q.rows,q.code,q.marked,q.mark⟩

/-- The same fields as PreparedSource.factorSpec, but the ring and the
idempotent code are supplied as encoded data, not existential witnesses. -/
def fromInputs {r Q n d : ℕ} (p : QueryStreamSourceRuntime.Runtime r Q d)
    (hz : BinaryArithmetic.toNat p.cache.zero.val < 3^p.t)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (q : LeafQueryFrontend.Query) (J : ℕ)
    (source : List (List (SAT.Literal (Fin n))))
    (hc : q.clauses = HashInputProgram.Expansion.encodedClauses source)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 p.t) d)
    (width : List Bool) (hw : width.length = baseWidth 3 p.t)
    (code : RingProgram.Code (RingProgram.ScalarCode 3 p.t) (3*p.t)) :
    Runtime r Q n d :=
  ⟨p,hz,ps,P,p.t,J,theta,width,hw,p.minusOne,source,
    q.rows.map (List.map (fun a => (Fin.cast (congrArg List.length hc) a.1,a.2))),
    code,q.mark.isSome,(q.mark.map Fin.val).getD 0⟩

theorem fromInputs_eq {r Q n d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (q : LeafQueryFrontend.Query) (hv : q.Valid) (J : ℕ) (hJ : 0 < J)
    (source : List (List (SAT.Literal (Fin n))))
    (hc : q.clauses = HashInputProgram.Expansion.encodedClauses source)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 p.t) d)
    (width : List Bool) (hw : width.length = baseWidth 3 p.t)
    (code : RingProgram.Code (RingProgram.ScalarCode 3 p.t) (3*p.t)) :
    fromInputs (QueryStreamSourceRuntime.ofParameters p) p.hz ps P q J
      source hc theta width hw code =
      ofSpec (PreparedSource.factorSpec p ps P q hv J hJ source hc theta width hw code) := rfl

def pairedRows {r Q d : ℕ} (p : QueryStreamSourceRuntime.Runtime r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal : ℕ) (assignment : Fin ambient → Bool) :
    List (DensePolynomialProgram.Fixed.Array (baseWidth 3 p.t) d (p.R+1) × Bool) :=
  List.ofFn fun owner : Fin ambient =>
    (⟨QueryStreamSourceRuntime.coefficientRun p ps P ambient factor literal owner.val,
      by simp [QueryStreamSourceRuntime.coefficientRun]⟩,assignment owner)

theorem pairedRows_eq {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal : ℕ) (assignment : Fin ambient → Bool) :
    pairedRows (QueryStreamSourceRuntime.ofParameters p) ps P ambient factor literal assignment =
      pairedCoefficientRows p ps P ambient factor literal assignment := rfl

def sourceContextRuntime {r Q n d : ℕ} (q : Runtime r Q n d) :
    Context 3 q.p.t n d :=
  ⟨q.p.modulus, q.p.cache, q.hz,
    HornerProgram.modelTable q.p.t q.p.model q.p.modulus q.p.cache,
    q.u, q.J, q.width, q.widthLength⟩

def factorKindRuntime {r Q n d : ℕ} (q : Runtime r Q n d)
    (f : ℕ) : FactorKind 3 q.p.t n d :=
  if h : f < q.rows.length then
    .hash (HashInputProgram.Expansion.weightedRow q.p.t d q.source q.rows[f])
      (List.ofFn (IdempotentApplyProgram.coefficientTriple q.p.t q.code))
  else if q.marked && decide (f = q.rows.length) then
    .marked (q.source[q.mark]?.getD [])
  else .neutral

def sourceIncidenceRuntime {r Q n d : ℕ} (q : Runtime r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (f : ℕ) (j : Fin n) :
    FactorRaw 3 q.p.t n d :=
  let ops := SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache
  if j ∈ H then
    highIncidenceRun q.u q.J (if x j then ops.oneRun.1 else ops.zeroRun.1)
  else
    let rows := pairedRows q.p q.ps q.packing n f j.val x
    let h : rows.length = n := by simp [rows, pairedRows]
    let correction : Finset (Fin rows.length) :=
      cast (congrArg (fun k => Finset (Fin k)) h.symm) U
    reindexFactorRaw h
      (lowIncidenceRun q.p.t q.p.model q.p.modulus q.p.cache
        q.J (q.p.R+1) q.theta rows correction)

def sourceProductRuntime {r Q n d : ℕ} (q : Runtime r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (ids : List ℕ) :
    FactorRaw 3 q.p.t n d :=
  let ops := SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache
  let one := highIncidenceRun (n := n) q.u q.J ops.oneRun.1
  factorProductRun (sourceContextRuntime q) q.minus one
    (sourceIncidenceRuntime q H U x) (factorKindRuntime q) ids

def sourceHeadRuntime {r Q n d h rows : ℕ} (q : Runtime r Q n d)
    (H U : Finset (Fin n)) (A : Fin rows → Fin h → ℤ)
    (rep : Fin (2 ^ h)) (E : Finset (Fin h))
    (assignment : Fin (2 ^ h) → Fin n → Bool) (ids : List ℕ) :
    FactorRaw 3 q.p.t n d :=
  restrictedHeadScan 3 q.p.t q.p.modulus q.p.cache A rep E
    (fun i => sourceProductRuntime q H U (assignment i) ids)

def orderedHeadRuntime {r Q n d : ℕ} (q : Runtime r Q n d)
    (H E U : Finset (Fin n)) (high : H → Bool) (head : Fin n → Fin r)
    (js : Fin r → List ℕ) (hb : ∀ g v, v ∈ js g → v < n)
    (A : (g : Fin r) → Fin q.ps.length → Fin (js g).length → ℤ)
    (rep : (g : Fin r) → Fin (2^(js g).length))
    (g : Fin r) (ids : List ℕ) :=
  sourceHeadRuntime q H U (A g) (rep g) (orderedSupport (js g) (hb g) E)
    (orderedCandidateRun H high head js rep g) ids

def orderedLeafRuntime {r Q n d : ℕ} (q : Runtime r Q n d)
    (H E U : Finset (Fin n)) (high : H → Bool) (head : Fin n → Fin r)
    (js : Fin r → List ℕ) (hb : ∀ g v, v ∈ js g → v < n)
    (A : (g : Fin r) → Fin q.ps.length → Fin (js g).length → ℤ)
    (rep : (g : Fin r) → Fin (2^(js g).length)) (ids : Fin r → List ℕ) :=
  dictionaryLeafRun (t := q.u) (J := q.J)
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache)
    (fun g => orderedHeadRuntime q H E U high head js hb A rep g (ids g))

/-- Only the proof of matrix dimension transport is needed during execution.
The semantic SourceFacts record remains in the comparison theorem. -/
def leafRuntime (s : ProducedSource) {d : ℕ}
    (q : Runtime s.input.r s.input.Q s.input.n d)
    (H E U : Finset (Fin s.input.n)) (high : H → Bool)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (dimension : q.ps.length = s.input.D)
    (rep : (g : Fin s.input.r) → Fin (2^s.headSize g.val)) :=
  orderedLeafRuntime q H E U high (head s.input.node)
    (fun g => LeafHeadSetupProgram.selectedHeads s.input.n s.input.rows s.input.low
      (s.base + g.val))
    (fun _ => HeadIdentifierProgram.chosenIds_bound _ _)
    (fun g j i => SignatureTupleLoader.integerMatrix s.input s.owner
      (s.base + g.val) (Fin.cast dimension j) i)
    rep (QueryVisitorHead.factorIds s.input)

def pairRuntime (s : ProducedSource) {d : ℕ}
    (q : Runtime s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (dimension : q.ps.length = s.input.D)
    (E U : Finset (Fin (s.input.n-H.card))) :=
  let ops := truncProgram
    (RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache) q.J
  codedTupleRun s.key s.input.r ops.zeroRun.1 (fun a b => (ops.addRun a b).1)
    (fun ancestors => (leafRuntime s q H
      (E.image (fun i => (HighIncidenceProgram.freeOrder H i).val))
      (U.image (fun i => (HighIncidenceProgram.freeOrder H i).val))
      high head dimension (fun g => (ancestors g).val)).1)

def signedRuntime (s : ProducedSource) {d : ℕ}
    (q : Runtime s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (dimension : q.ps.length = s.input.D) :=
  codedPairRun (truncProgram
    (RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache) q.J)
    (s.input.n-H.card) q.J (fun word =>
      pairRuntime s q H high head dimension
        (QueryPairEvaluation.outer (s.input.n-H.card) word)
        (QueryPairEvaluation.inner (s.input.n-H.card) word))

-- These equations compare physical output bytes, not just their denotations.
set_option maxHeartbeats 12000000

theorem leafRuntime_eq (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H E U : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (rep : (g : Fin s.input.r) → Fin (2^s.headSize g.val)) :
    leafRuntime s (ofSpec q) H E U high head facts.dimension rep =
      producedLeafRun s q H E U high owner head facts rep := by
  rfl

theorem pairRuntime_eq (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (E U : Finset (Fin (s.input.n-H.card))) :
    pairRuntime s (ofSpec q) H high head facts.dimension E U =
      QueryStreamSignedIntegration.producedPairRun s q H high owner head facts E U := by
  unfold pairRuntime QueryStreamSignedIntegration.producedPairRun
  dsimp only
  simp only [leafRuntime_eq s q H _ _ high owner head facts]


theorem signedRuntime_eq (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head) :
    signedRuntime s (ofSpec q) H high head facts.dimension =
      QueryStreamSignedIntegration.producedSignedRun s q H high owner head facts := by
  unfold signedRuntime QueryStreamSignedIntegration.producedSignedRun
  simp only [pairRuntime_eq s q H high owner head facts]

theorem signedRuntime_correct (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (hu : q.u = q.p.t) :
    decodeArray q.p.ops.decode (signedRuntime s (ofSpec q) H high head facts.dimension) =
      ∑ pair ∈ BooleanDifferences.pairFamily (s.input.n-H.card) q.J,
        (-1)^(pair.1.card-pair.2.card) *
          QueryPairEvaluation.pairValue s q H high owner head facts pair.1 pair.2 := by
  rw [signedRuntime_eq s q H high owner head facts]
  exact QueryStreamSignedIntegration.producedSignedRun_correct s q H high owner head facts hu

#print axioms fromInputs_eq
#print axioms pairedRows_eq
#print axioms leafRuntime_eq
#print axioms pairRuntime_eq
#print axioms signedRuntime_eq
#print axioms signedRuntime_correct

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFactorRuntime
