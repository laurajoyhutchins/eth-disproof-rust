import QueryStreamPreparedSource

/-! Runtime factor and head evaluation without constructing a semantic bank.
The original factor specification is an interpretation in the proofs only. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedSource

open OAI SqrtLog SubexpLiftRing SubexpQuarticRing SubexpSymbolicCost
open LayoutProgram LeafProgram LeafHeadSetupProgram
open Subexp.ConstructivePacking MulticolorTypes
open HashCircuitProgram HashCircuitProgram.Native NativeSemantics
open MomentsProgram TruncatedRingProgram
open QueryStreamConstructiveLeaf

structure RuntimeFactor (s : LeafHeadSetupProgram.Native.Inputs) (t d : ℕ) where
  bank : RuntimeBank s t d
  query : LeafQueryFrontend.Query
  valid : query.Valid
  source : List (List (SAT.Literal (Fin s.n)))
  clauses : query.clauses = HashInputProgram.Expansion.encodedClauses source
  J : ℕ
  hJ : 0 < J

namespace RuntimeFactor

variable {s : LeafHeadSetupProgram.Native.Inputs} {t d : ℕ}

def packing (q : RuntimeFactor s t d) :
    PackingData (Fin s.plans.length) (UniversalType s.r s.Q 1) :=
  PackingIncidenceInput.reindexPacking s.plans_length.symm s.packing

def theta (q : RuntimeFactor s t d) := RingNodeProgram.nodeCode t d (s.node.val+1)

def width (q : RuntimeFactor s t d) := List.replicate (baseWidth 3 t) true

def rows (q : RuntimeFactor s t d) :=
  q.query.rows.map (List.map (fun a => (Fin.cast (congrArg List.length q.clauses) a.1,a.2)))

def marked (q : RuntimeFactor s t d) := q.query.mark.isSome

def mark (q : RuntimeFactor s t d) := (q.query.mark.map Fin.val).getD 0

def digits (q : RuntimeFactor s t d) :=
  List.ofFn (IdempotentApplyProgram.coefficientTriple t q.bank.payload.indicator)

noncomputable def semantic (q : RuntimeFactor s t d) : Factor.Spec s.r s.Q s.n d :=
  factorSpecRun q.bank.semantic s.plans q.packing q.query q.valid q.J q.hJ
    q.source q.clauses q.theta q.width (by simp [width]) q.bank.payload.indicator

def contextRun (q : RuntimeFactor s t d) : Context 3 t s.n d :=
  ⟨q.bank.payload.ring.modulus, q.bank.payload.ring.cache, q.bank.canonicalZero,
    HornerProgram.modelTable t q.bank.payload.ring.model
      q.bank.payload.ring.modulus q.bank.payload.ring.cache,
    t, q.J, q.width, by simp [width]⟩

theorem contextRun_eq (q : RuntimeFactor s t d) :
    q.contextRun = sourceContextRun q.semantic := rfl

def kindRun (q : RuntimeFactor s t d) (f : ℕ) : FactorKind 3 t s.n d :=
  if h : f < q.rows.length then
    .hash (HashInputProgram.Expansion.weightedRow t d q.source q.rows[f]) q.digits
  else if q.marked && decide (f = q.rows.length) then
    .marked (q.source[q.mark]?.getD [])
  else .neutral

theorem kindRun_eq (q : RuntimeFactor s t d) (f : ℕ) :
    q.kindRun f = sourceFactorKind q.semantic f := rfl

def coefficientRowsRun (q : RuntimeFactor s t d) (f j : ℕ) (x : Fin s.n → Bool) :
    List (DensePolynomialProgram.Fixed.Array (baseWidth 3 t) d (s.R+1) × Bool) :=
  List.ofFn fun owner : Fin s.n =>
    (⟨q.bank.rowCoefficientsRun q.packing s.n f j owner.val,
      by simp [RuntimeBank.rowCoefficientsRun]⟩, x owner)

theorem coefficientRowsRun_eq (q : RuntimeFactor s t d) (f j : ℕ) (x : Fin s.n → Bool) :
    q.coefficientRowsRun f j x =
      pairedCoefficientRows q.semantic.p q.semantic.ps q.semantic.packing s.n f j x := rfl

def incidenceRun (q : RuntimeFactor s t d)
    (H U : Finset (Fin s.n)) (x : Fin s.n → Bool) (f : ℕ) (j : Fin s.n) :
    FactorRaw 3 t s.n d :=
  if j ∈ H then
    highIncidenceRun t q.J (if x j then q.bank.program.oneRun.1 else q.bank.program.zeroRun.1)
  else
    let rows := q.coefficientRowsRun f j.val x
    let h : rows.length = s.n := by simp [rows, coefficientRowsRun]
    let correction : Finset (Fin rows.length) :=
      cast (congrArg (fun k => Finset (Fin k)) h.symm) U
    reindexFactorRaw h
      (lowIncidenceRun t q.bank.payload.ring.model q.bank.payload.ring.modulus
        q.bank.payload.ring.cache q.J (s.R+1) q.theta rows correction)

theorem incidenceRun_eq (q : RuntimeFactor s t d)
    (H U : Finset (Fin s.n)) (x : Fin s.n → Bool) (f : ℕ) (j : Fin s.n) :
    q.incidenceRun H U x f j = sourceIncidenceRun q.semantic H U x f j := rfl

def productRun (q : RuntimeFactor s t d)
    (H U : Finset (Fin s.n)) (x : Fin s.n → Bool) (ids : List ℕ) :
    FactorRaw 3 t s.n d :=
  factorProductRun q.contextRun q.bank.minusOne
    (highIncidenceRun t q.J q.bank.program.oneRun.1)
    (q.incidenceRun H U x) q.kindRun ids

theorem productRun_eq (q : RuntimeFactor s t d)
    (H U : Finset (Fin s.n)) (x : Fin s.n → Bool) (ids : List ℕ) :
    q.productRun H U x ids = sourceProductRun q.semantic H U x ids := rfl

theorem productRun_good (q : RuntimeFactor s t d)
    (H U : Finset (Fin s.n)) (x : Fin s.n → Bool) (ids : List ℕ) :
    Good ∅ t q.J (q.productRun H U x ids) :=
  by
  rw [q.productRun_eq]
  exact sourceProductRun_good q.semantic H U x ids

def headRun (q : RuntimeFactor s t d) {h rows : ℕ}
    (H U : Finset (Fin s.n)) (A : Fin rows → Fin h → ℤ)
    (rep : Fin (2^h)) (E : Finset (Fin h))
    (assignment : Fin (2^h) → Fin s.n → Bool) (ids : List ℕ) :
    FactorRaw 3 t s.n d :=
  restrictedHeadScan 3 t q.bank.payload.ring.modulus q.bank.payload.ring.cache
    A rep E (fun i => q.productRun H U (assignment i) ids)

theorem headRun_eq (q : RuntimeFactor s t d) {h rows : ℕ}
    (H U : Finset (Fin s.n)) (A : Fin rows → Fin h → ℤ)
    (rep : Fin (2^h)) (E : Finset (Fin h))
    (assignment : Fin (2^h) → Fin s.n → Bool) (ids : List ℕ) :
    q.headRun H U A rep E assignment ids =
      sourceHeadRun q.semantic H U A rep E assignment ids := rfl

def orderedHeadRun (q : RuntimeFactor s t d)
    (H E U : Finset (Fin s.n)) (high : H → Bool) (head : Fin s.n → Fin s.r)
    (js : Fin s.r → List ℕ) (hb : ∀ g v, v ∈ js g → v < s.n)
    (A : (g : Fin s.r) → Fin s.plans.length → Fin (js g).length → ℤ)
    (rep : (g : Fin s.r) → Fin (2^(js g).length))
    (g : Fin s.r) (ids : List ℕ) :=
  q.headRun H U (A g) (rep g) (orderedSupport (js g) (hb g) E)
    (orderedCandidateRun H high head js rep g) ids

def leafRun (q : RuntimeFactor s t d)
    (H E U : Finset (Fin s.n)) (high : H → Bool) (head : Fin s.n → Fin s.r)
    (js : Fin s.r → List ℕ) (hb : ∀ g v, v ∈ js g → v < s.n)
    (A : (g : Fin s.r) → Fin s.plans.length → Fin (js g).length → ℤ)
    (rep : (g : Fin s.r) → Fin (2^(js g).length)) (ids : Fin s.r → List ℕ) :=
  dictionaryLeafRun (t := t) (J := q.J) q.bank.program
    (fun g => q.orderedHeadRun H E U high head js hb A rep g (ids g))

theorem leafRun_eq (q : RuntimeFactor s t d)
    (H E U : Finset (Fin s.n)) (high : H → Bool) (head : Fin s.n → Fin s.r)
    (js : Fin s.r → List ℕ) (hb : ∀ g v, v ∈ js g → v < s.n)
    (A : (g : Fin s.r) → Fin s.plans.length → Fin (js g).length → ℤ)
    (rep : (g : Fin s.r) → Fin (2^(js g).length)) (ids : Fin s.r → List ℕ) :
    q.leafRun H E U high head js hb A rep ids =
      QueryStreamConstructiveLeaf.orderedLeafRun q.semantic H E U high head js hb A rep ids :=
  rfl

#print axioms contextRun_eq
#print axioms incidenceRun_eq
#print axioms productRun_eq
#print axioms headRun_eq
#print axioms leafRun_eq

end RuntimeFactor

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedSource
