import QueryStreamConstructiveRing
import QueryStreamConstructivePacking
import QueryStreamConstructiveLeaf
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafHeadSetupProgramNativeAddressedQuery
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramPreparedSpec
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramPreparedCacheCanonical
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LayoutDenominatorProgramQuery
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.EncodingBounds
import OAI.Algorithms.SubexponentialSAT.SqrtLog.IntegerRingLiftProgramSigned

/-! Executable numerical preparation. Source geometry is an explicit native
input; the mathematical denominator unit remains a proof-side view. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedSource

open OAI SqrtLog SubexpLiftRing SubexpQuarticRing SubexpSymbolicCost
open LayoutProgram LeafProgram LeafHeadSetupProgram
open Subexp.ConstructivePacking MulticolorTypes
open HashCircuitProgram HashCircuitProgram.Native NativeSemantics
open MomentsProgram
open QueryStreamConstructiveRing

/-- Compute integer source coefficients with the original binary scanner,
    not semantic quotient-ring coordinates or a unary magnitude loop. -/
def integerRun {C : Type*} (ops : RingProgram C) (z : ℤ) : C :=
  IntegerRingLiftProgram.signedValue
    (fun a b => (ops.mulRun a b).1) (fun a b => (ops.addRun a b).1)
    ops.zeroRun.1 ops.oneRun.1 (ops.negRun ops.oneRun.1).1
    (countWord z.toNat) (countWord (-z).toNat)

theorem integerRun_correct {C A : Type*} [CommRing A]
    (ops : RepresentedRing C A) (z : ℤ) :
    ops.decode (integerRun ops.program z) = (z : A) := by
  unfold integerRun
  rw [IntegerRingLiftProgram.signedValue_decode ops.decode _ _
    ops.mul_correct ops.add_correct _ _ _ ops.zero_correct ops.one_correct
    (by rw [ops.neg_correct, ops.one_correct]), countWord_toNat, countWord_toNat]
  have h : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
  rw [h]

/-- Generate fixed-width cache words in the exact original order. -/
def cacheWordsRun (s : LeafHeadSetupProgram.Native.Inputs) : List (List Bool) :=
  (List.range s.R).map (fun i =>
    fixedBits s.width.length (LayoutCoefficientRecurrence.H s.height.length i))

/-- Overflow is checked against the original mathematical natural values.
    In particular, truncated fixed-width words are never silently accepted. -/
def checkedCacheRun (s : LeafHeadSetupProgram.Native.Inputs) :
    Option {words : List (List Bool) // CacheCorrect s.height (unary s.R) s.width words} :=
  let words := cacheWordsRun s
  if h : words.map BinaryArithmetic.toNat =
      (List.range s.R).map (LayoutCoefficientRecurrence.H s.height.length) then
    some ⟨words, by
      refine ⟨?_, ?_, ?_⟩
      · simp [words, cacheWordsRun, unary]
      · intro w hw
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
        exact fixedBits_length _ _
      · simpa [unary] using h⟩
  else none

theorem cacheWordsRun_correct (s : LeafHeadSetupProgram.Native.Inputs)
    (h : ∀ i < s.R, LayoutCoefficientRecurrence.H s.height.length i < 2^s.width.length) :
    CacheCorrect s.height (unary s.R) s.width (cacheWordsRun s) := by
  refine ⟨by simp [cacheWordsRun, unary], ?_, ?_⟩
  · intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact fixedBits_length _ _
  · simp only [cacheWordsRun, List.map_map, Function.comp_def, unary, List.length_replicate]
    apply List.map_congr_left
    intro i hi
    exact toNat_fixedBits_of_lt _ _ (h i (List.mem_range.mp hi))

theorem checkedCacheRun_complete (s : LeafHeadSetupProgram.Native.Inputs)
    (h : ∀ i < s.R, LayoutCoefficientRecurrence.H s.height.length i < 2^s.width.length) :
    ∃ out, checkedCacheRun s = some out ∧ out.val = cacheWordsRun s := by
  have hc := cacheWordsRun_correct s h
  unfold checkedCacheRun
  dsimp only
  have hv := hc.2.2
  simp only [unary, List.length_replicate] at hv
  simp only [dif_pos hv]
  exact ⟨_, rfl, rfl⟩

/-- Ring, inverse half, generated indicator, and denominator inverse are
    executable numerical data; no target polynomial or count is stored. -/
structure Payload (t d : ℕ) where
  ring : PreparedRing t d
  half : SqrtLog.RingProgram.ScalarCode 3 t
  indicator : SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) (3*t)
  invDenom : SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d

def preparePayloadRun (t d R : ℕ) (ht : 0 < t) (hd : 0 < d) : Payload t d :=
  let p := prepareRun t d ht hd
  let half := (IdempotentProgram.halfRun
    (SqrtLog.RingProgram.scalarProgram 3 t p.modulus p.cache) t).1
  ⟨p, half, IdempotentProgram.binaryLiftWords t p.modulus p.cache half,
    LayoutDenominatorProgramQuery.value t p.model p.modulus p.cache half R⟩

theorem preparePayloadRun_indicator (t d R : ℕ) (ht : 0 < t) (hd : 0 < d) :
    let p := preparePayloadRun t d R ht hd
    p.indicator = IdempotentProgram.binaryLiftWords t p.ring.modulus p.ring.cache p.half :=
  rfl

theorem preparePayloadRun_half (t d R : ℕ) (ht : 0 < t) (hd : 0 < d) :
    let p := preparePayloadRun t d R ht hd
    2 * wordValue 3 t p.half = 1 := by
  exact IdempotentProgram.halfRun_inverse
    (SqrtLog.RingProgram.scalarRing 3 t (prepareRun t d ht hd).modulus
      (prepareRun t d ht hd).cache)

/-- Replace the original semantic integer encoder by the actual scanner.
    This adapter retains the mathematical denominator field; constructing
    that field at runtime is not required by the numerical row evaluator. -/
def bankWithIntegerRun {r Q d : ℕ} (p : SourceBank.Parameters r Q d) :
    SourceBank.Parameters r Q d :=
  { p with
    integerWord := integerRun (SqrtLog.RingProgram.modelProgram p.t p.model p.modulus p.cache)
    hinteger := integerRun_correct p.ops }

theorem bankWithIntegerRun_decode {r Q d : ℕ} (p : SourceBank.Parameters r Q d) (z : ℤ) :
    (bankWithIntegerRun p).ops.decode ((bankWithIntegerRun p).integerWord z) =
      (z : p.model.O p.t) :=
  (bankWithIntegerRun p).hinteger z

/-- Construct the actual factor record from checked geometry, prepared bank,
    original query words and generated indicator. The identity dictionary
    comes from executable ring callbacks, not a semantic coefficient. -/
def factorSpecRun {r Q n d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (q : LeafQueryFrontend.Query) (hv : q.Valid) (J : ℕ) (hJ : 0 < J)
    (source : List (List (SAT.Literal (Fin n))))
    (hc : q.clauses = HashInputProgram.Expansion.encodedClauses source)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 p.t) d)
    (width : List Bool) (hw : width.length = baseWidth 3 p.t)
    (code : SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 p.t) (3*p.t)) :
    Factor.Spec r Q n d where
  p := p
  ps := ps
  packing := P
  u := p.t
  J := J
  hu := p.ht
  hJ := hJ
  theta := theta
  width := width
  widthLength := hw
  minus := p.minusOne
  minusValue := p.hminus
  one := NodeNative.originEntries
    (SqrtLog.RingProgram.modelProgram p.t p.model p.modulus p.cache).oneRun.1
  oneGood := PreparedSource.origin_good p p.t J p.ht hJ
  oneValue := PreparedSource.origin_value p p.t J p.ht hJ
  source := source
  rows := q.rows.map (List.map (fun a => (Fin.cast (congrArg List.length hc) a.1,a.2)))
  bitWidth := q.width.length
  bitWidthPositive := hv.1
  sourceBound := by simpa only [hc] using hv.2.2.2.1
  code := code
  marked := q.mark.isSome
  mark := (q.mark.map Fin.val).getD 0
  markValid := by
    have h := PreparedSource.markIndex_valid q
    simpa only [PreparedSource.markIndex, hc,
      HashInputProgram.Expansion.encodedClauses, List.length_map] using h

theorem factorSpecRun_eq {r Q n d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (q : LeafQueryFrontend.Query) (hv : q.Valid) (J : ℕ) (hJ : 0 < J)
    (source : List (List (SAT.Literal (Fin n))))
    (hc : q.clauses = HashInputProgram.Expansion.encodedClauses source)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 p.t) d)
    (width : List Bool) (hw : width.length = baseWidth 3 p.t)
    (code : SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 p.t) (3*p.t)) :
    factorSpecRun p ps P q hv J hJ source hc theta width hw code =
      PreparedSource.factorSpec p ps P q hv J hJ source hc theta width hw code := rfl

#print axioms integerRun_correct
#print axioms cacheWordsRun_correct
#print axioms checkedCacheRun_complete
#print axioms preparePayloadRun_half
#print axioms bankWithIntegerRun_decode
#print axioms factorSpecRun_eq


section NativeGeometry

open LeafParametersProgram
open QueryStreamConstructivePacking
open Subexp

/-- A computable copy of the original proof-side packing problem constructor. -/
def packingProblemRun (q : LeafQueryFrontend.Query) (k : ℕ)
    (hg : Guard (q.input k)) : PackingCallerProgram.Problem where
  scopes := q.scopeRows
  n := BinaryArithmetic.toNat q.ambient
  mask := q.forward
  mask_le := by simp [LeafQueryFrontend.Query.forward, LeafQueryFrontend.highMask]
  r := (produce (q.input k)).r
  Q := (produce (q.input k)).Q
  s := (produce (q.input k)).epsilonDen
  hr := lt_of_lt_of_le (by decide : 0 < 2) (produce_r_ge_two _)
  hQ := by have h := hg.2.2.2.2.2.2.1; omega
  hs := produce_epsilonDen_pos _ hg.2.2.2.1

theorem packingProblemRun_eq (q : LeafQueryFrontend.Query) (k : ℕ)
    (hg : Guard (q.input k)) :
    packingProblemRun q k hg = LeafProgram.Query.packingProblem q k hg := rfl

/-- Construct addressed native source geometry directly from the guarded
    query and the selected assignment words. The bound proofs are inherited
    from the pinned native constructor; no chosen cache or matrix is used. -/
def nativeInputsRun (q : LeafQueryFrontend.Query) (k : ℕ)
    (hg : Guard (q.input k))
    (a : Word (packingProblemRun q k hg).r (packingProblemRun q k hg).Q)
    (tail : List (Word (packingProblemRun q k hg).r (packingProblemRun q k hg).Q))
    (i : Fin (packingProblemRun q k hg).Q) : LeafHeadSetupProgram.Native.Inputs where
  n := (packingProblemRun q k hg).n
  N := (packingProblemRun q k hg).factors
  r := (packingProblemRun q k hg).r
  Q := (packingProblemRun q k hg).Q
  D := (packingProblemRun q k hg).incidences
  R := (produce (q.input k)).R
  occurrence := (q.input k).occurrence
  packing := packingRun (packingProblemRun q k hg) a tail
  node := i
  plans := PackingIncidenceInput.addressedEntries q.scopeRows
    (packingProblemRun q k hg).n q.forward
  rows := ((packingProblemRun q k hg).words a tail).map ReadPlan.encodeWord
  low := q.forward.map Bool.not
  height := unary (TailInterval.intervalStart (produce (q.input k)).r
    (produce (q.input k)).Q (produce (q.input k)).R)
  width := unary (1+2*(TailInterval.intervalStart (produce (q.input k)).r
    (produce (q.input k)).Q (produce (q.input k)).R)*(produce (q.input k)).R+
      (produce (q.input k)).Q)
  plans_length := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).plans_length
  rows_length := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).rows_length
  rows_width := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).rows_width
  height_le := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).height_le
  width_boot := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).width_boot
  width_node := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).width_node
  fiber_degree := (LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i).fiber_degree

theorem nativeInputsRun_eq (q : LeafQueryFrontend.Query) (k : ℕ)
    (hg : Guard (q.input k))
    (a : Word (packingProblemRun q k hg).r (packingProblemRun q k hg).Q)
    (tail : List (Word (packingProblemRun q k hg).r (packingProblemRun q k hg).Q))
    (i : Fin (packingProblemRun q k hg).Q) :
    nativeInputsRun q k hg a tail i =
      LeafHeadSetupProgram.Native.queryInputsAddressed q k hg a tail i := by
  unfold nativeInputsRun LeafHeadSetupProgram.Native.queryInputsAddressed
    LeafHeadSetupProgram.Native.queryInputs
  rw [packingRun_eq]
  rfl

#print axioms packingProblemRun_eq
#print axioms nativeInputsRun_eq

end NativeGeometry


section RuntimeBank

open SubexpRepresentedRows SubexpTaylorExecution
open QueryStreamConstructiveLeaf

/-- A fully numerical bank. The mathematical quotient-ring unit is not a
    stored field. The generation and cache certificates are erased proofs. -/
structure RuntimeBank (s : LeafHeadSetupProgram.Native.Inputs) (t d : ℕ) where
  ht : 0 < t
  hd : 0 < d
  hfield : s.Q < 3^d
  payload : Payload t d
  generated : payload = preparePayloadRun t d s.R ht hd
  words : List (List Bool)
  correct : CacheCorrect s.height (unary s.R) s.width words

/-- Refuse a failed fixed-width cache check; no semantic witness is chosen. -/
def prepareBankRun (s : LeafHeadSetupProgram.Native.Inputs) (t d : ℕ)
    (ht : 0 < t) (hd : 0 < d) (hfield : s.Q < 3^d) :
    Option (RuntimeBank s t d) :=
  match checkedCacheRun s with
  | none => none
  | some words =>
    some ⟨ht, hd, hfield, preparePayloadRun t d s.R ht hd, rfl, words.val, words.property⟩

namespace RuntimeBank

variable {s : LeafHeadSetupProgram.Native.Inputs} {t d : ℕ}

def program (b : RuntimeBank s t d) :=
  SqrtLog.RingProgram.modelProgram t b.payload.ring.model
    b.payload.ring.modulus b.payload.ring.cache

def minusOne (b : RuntimeBank s t d) :=
  LeafProgram.Constants.constantCode d b.payload.ring.cache.minusOne b.payload.ring.cache.zero

def nodeCache (b : RuntimeBank s t d) :=
  SourceCache.native (Q := s.Q) t b.payload.ring.model
    b.payload.ring.modulus b.payload.ring.cache b.minusOne

noncomputable def ops (b : RuntimeBank s t d) :=
  SqrtLog.RingProgram.modelRing t b.ht b.hd b.payload.ring.model
    b.payload.ring.modulus b.payload.ring.cache

theorem canonicalZero (b : RuntimeBank s t d) :
    BinaryArithmetic.toNat b.payload.ring.cache.zero.val < 3^t := by
  rw [b.generated]
  exact SqrtLog.RingProgram.prepareScalarCache_zero_canonical 3 t _ b.ht

theorem minusOne_correct (b : RuntimeBank s t d) :
    b.ops.decode b.minusOne = -1 :=
  LeafProgram.Constants.minusOne_decode _ b.ht b.hd _ _ _

theorem denominator_correct (b : RuntimeBank s t d) :
    b.ops.decode b.payload.invDenom * (2 : b.payload.ring.model.O t)^(s.R-1) = 1 := by
  have hh : 2 * wordValue 3 t b.payload.half = 1 := by
    rw [b.generated]
    exact preparePayloadRun_half t d s.R b.ht b.hd
  have he : b.payload.invDenom = LayoutDenominatorProgramQuery.value t
      b.payload.ring.model b.payload.ring.modulus b.payload.ring.cache b.payload.half s.R := by
    rw [b.generated]
    rfl
  rw [he]
  exact LayoutDenominatorProgram.value_inverse t b.ht b.hd _ _ _ _ _ _
    (LeafProgram.Constants.zero_decode _ b.ht b.hd _ _ _)
    (LeafProgram.Constants.one_decode _ b.ht b.hd _ _ _)
    (LeafProgram.Constants.minusOne_decode _ b.ht b.hd _ _ _)
    b.payload.half hh s.R

/-- Interpretation only: the original semantic parameter record is never
    constructed by a runtime call. Its integer encoder is the same scanner
    as the numerical bank, so all existing row proofs remain reusable. -/
noncomputable def semantic (b : RuntimeBank s t d) : SourceBank.Parameters s.r s.Q d :=
  bankWithIntegerRun (SourceBank.Parameters.ofInputs s b.words b.correct
    t b.ht b.hd b.payload.ring.model b.payload.ring.modulus b.payload.ring.cache
    b.canonicalZero b.minusOne b.payload.invDenom b.minusOne_correct
    b.denominator_correct b.hfield)

/-- Construct a source row exclusively from finite ring codes. -/
def localRowRun (b : RuntimeBank s t d) (u y : UniversalType s.r s.Q 1) :=
  LayoutProgram.sourceCode b.program b.nodeCache (integerRun b.program)
    b.payload.invDenom s.height.length s.R u 0 y

theorem localRowRun_eq (b : RuntimeBank s t d) (u y : UniversalType s.r s.Q 1) :
    b.localRowRun u y = localSourceRun b.semantic u y := rfl

theorem localRowRun_correct (b : RuntimeBank s t d) (u y : UniversalType s.r s.Q 1) :
    (mapCode b.ops.decode (b.localRowRun u y)).denote = b.semantic.rows u y :=
  localSourceRun_correct b.semantic u y

/-- The existing packed-entry and owner-fiber algorithms are unchanged. -/
def packedRowRun (b : RuntimeBank s t d) {D : ℕ}
    (P : PackingData (Fin D) (UniversalType s.r s.Q 1)) (row col : ℕ) :=
  if hr : row < D then
    if hc : col < D then
      LayoutProgram.packedCode b.program P b.localRowRun ⟨row, hr⟩ ⟨col, hc⟩
    else .constant b.program.zeroRun.1
  else .constant b.program.zeroRun.1

theorem packedRowRun_eq (b : RuntimeBank s t d) {D : ℕ}
    (P : PackingData (Fin D) (UniversalType s.r s.Q 1)) (row col : ℕ) :
    b.packedRowRun P row col = packedSourceRun b.semantic P row col := rfl

def rowCodeRun (b : RuntimeBank s t d)
    (P : PackingData (Fin s.plans.length) (UniversalType s.r s.Q 1))
    (ambient factor literal owner : ℕ) :=
  if (literal, ambient + factor) ∈ s.plans then
    sumCode b.program.zeroRun.1
      ((LayoutOwnerFiberProgram.fiberIndices owner 0 s.plans).map
        (b.packedRowRun P (s.plans.idxOf (literal, ambient + factor))))
  else .constant b.program.zeroRun.1

theorem rowCodeRun_eq (b : RuntimeBank s t d)
    (P : PackingData (Fin s.plans.length) (UniversalType s.r s.Q 1))
    (ambient factor literal owner : ℕ) :
    b.rowCodeRun P ambient factor literal owner =
      sourceRowCodeRun b.semantic s.plans P ambient factor literal owner := rfl

def rowCoefficientsRun (b : RuntimeBank s t d)
    (P : PackingData (Fin s.plans.length) (UniversalType s.r s.Q 1))
    (ambient factor literal owner : ℕ) :=
  let cs := (compileCodeProgram b.program (b.rowCodeRun P ambient factor literal owner)).1
  List.ofFn fun i : Fin (s.R+1) => (readProgram b.program.zeroRun.1 cs i.val).1

theorem rowCoefficientsRun_eq (b : RuntimeBank s t d)
    (P : PackingData (Fin s.plans.length) (UniversalType s.r s.Q 1))
    (ambient factor literal owner : ℕ) :
    b.rowCoefficientsRun P ambient factor literal owner =
      coefficientRowRun b.semantic s.plans P ambient factor literal owner := rfl

end RuntimeBank

example : integerRun intProgram (-17) = -17 := by decide
example : integerRun intProgram 0 = 0 := by decide
example : integerRun intProgram 19 = 19 := by decide

#print axioms RuntimeBank.denominator_correct
#print axioms RuntimeBank.localRowRun_correct
#print axioms RuntimeBank.rowCoefficientsRun_eq

end RuntimeBank

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedSource
