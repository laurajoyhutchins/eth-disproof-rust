import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.TruncatedRingProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLog.RingProgramModel
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.AttainedSignatures
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryProducerSpace
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryIncidenceSpace
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LayoutSourceRowsProgramSourceMeaning
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.FactorEvaluationSpace
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramFactorSpec
import OAI.Algorithms.SubexponentialSAT.SqrtLog.PerturbationAssemblySourceStored
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.FactorTableDenotation
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.FactorAssignmentCorrect
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryJetSemantics
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HeadSourceLocality
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryVisitorHead
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.SignatureKeySource
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.SignatureTupleRun
import OAI.Algorithms.SubexponentialSAT.SqrtLog.PackingIncidenceInputAddressed
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafStatisticsSemanticsEnumeration

/-!
# Constructive coded arithmetic for the QueryStream leaf

A leaf first multiplies its restricted full-signature head sums in the
original nested truncated ring, then applies the additive marker readout.
The coefficient representation is the original executable RingProgram;
decoding and ring laws occur only in correctness theorems.

This is a numerical arithmetic boundary for supplied head-sum codes, not
an implementation of the head rescan or a whole-CNF evaluator.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveLeaf

open scoped BigOperators
open SubexpSymbolicCost
open SqrtLog.TotalOrder
open SubexpLiftRing SubexpQuarticRing

variable {C R : Type*}

/-- Decode finite coefficient functions into the source's exact truncated type. -/
def decodeArray {n : ℕ} (decode : C → R) (a : Fin n → C) : Truncated R n :=
  ⟨fun i => decode (a i)⟩

/-- Out-of-range reads are the original program's zero code. -/
def readCode (ops : RingProgram C) {n : ℕ} (a : Fin n → C) (i : ℕ) : C :=
  if h : i < n then a ⟨i,h⟩ else ops.zeroRun.1

theorem readCode_correct [CommRing R] (ops : RepresentedRing C R)
    {n : ℕ} (a : Fin n → C) (i : ℕ) :
    ops.decode (readCode ops.program a i) = arrayCoeff (fun j => ops.decode (a j)) i := by
  by_cases h : i < n <;> simp [readCode, arrayCoeff, h, ops.zero_correct]

/-- One coefficient of convolution. The finite index list is exactly the
    antidiagonal of the requested output degree. Use the original measured
    scalar sum and multiplication, including their event charges. -/
def convolution (ops : RingProgram C) {n : ℕ} (a b : Fin n → C)
    (k : Fin n) : C × ℕ :=
  SqrtLog.RingProgram.sumRun ops
    (List.ofFn fun i : Fin (k.val + 1) =>
      ops.mulRun (readCode ops a i.val) (readCode ops b (k.val - i.val)))

theorem convolution_correct [CommRing R] (ops : RepresentedRing C R)
    {n : ℕ} (a b : Fin n → C) (k : Fin n) :
    ops.decode (convolution ops.program a b k).1 =
      (decodeArray ops.decode a * decodeArray ops.decode b).coeff k := by
  rw [convolution, SqrtLog.RingProgram.sumRun_correct, Truncated.coeff_mul]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, ops.mul_correct,
    readCode_correct, decodeArray]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun uv => arrayCoeff (fun i => ops.decode (a i)) uv.1 *
      arrayCoeff (fun i => ops.decode (b i)) uv.2) k.val,
    ← Fin.sum_univ_eq_sum_range] <;> rfl

/-- The code-level truncated-ring program. Tabulation materializes the output
    coefficients, and no semantic quotient-ring instance is executed. -/
def truncProgram (ops : RingProgram C) (n : ℕ) : RingProgram (Fin n → C) where
  zeroRun := SqrtLog.RingProgram.tabulateRun fun _ => ops.zeroRun
  oneRun := SqrtLog.RingProgram.tabulateRun fun i => if i.val = 0 then ops.oneRun else ops.zeroRun
  addRun a b := SqrtLog.RingProgram.tabulateRun fun i => ops.addRun (a i) (b i)
  mulRun a b := SqrtLog.RingProgram.tabulateRun fun k => convolution ops a b k
  negRun a := SqrtLog.RingProgram.tabulateRun fun i => ops.negRun (a i)

/-- Lift the source's coefficient representation through exactly one truncation.
    Only this proof-side record mentions the semantic ring. -/
noncomputable def representedTrunc [CommRing R] (ops : RepresentedRing C R)
    (n : ℕ) : RepresentedRing (Fin n → C) (Truncated R n) where
  decode := decodeArray ops.decode
  zeroRun := (truncProgram ops.program n).zeroRun
  oneRun := (truncProgram ops.program n).oneRun
  addRun := (truncProgram ops.program n).addRun
  mulRun := (truncProgram ops.program n).mulRun
  negRun := (truncProgram ops.program n).negRun
  zero_correct := by
    ext i
    simp [decodeArray, truncProgram, ops.zero_correct]
  one_correct := by
    ext i
    by_cases h : i.val = 0 <;>
      simp [decodeArray, truncProgram, h, ops.zero_correct, ops.one_correct]
  add_correct := by
    intro a b
    ext i
    simp [decodeArray, truncProgram, ops.add_correct]
  mul_correct := by
    intro a b
    ext i
    simpa only [decodeArray, truncProgram, SqrtLog.RingProgram.tabulateRun_eq]
      using convolution_correct ops a b i
  neg_correct := by
    intro a
    ext i
    simp [decodeArray, truncProgram, ops.neg_correct]

@[simp] theorem representedTrunc_program [CommRing R] (ops : RepresentedRing C R)
    (n : ℕ) : (representedTrunc ops n).program = truncProgram ops.program n := rfl

/-- Actual finite ordered product, with both multiplication and child costs. -/
def productRun (ops : RingProgram C) : List C → C × ℕ
  | [] => ops.oneRun
  | a :: as =>
    let rest := productRun ops as
    let out := ops.mulRun a rest.1
    (out.1, rest.2 + out.2 + 1)

theorem productRun_correct [CommRing R] (ops : RepresentedRing C R) (as : List C) :
    ops.decode (productRun ops.program as).1 = (as.map ops.decode).prod := by
  induction as with
  | nil => exact ops.one_correct
  | cons a as ih =>
    change ops.decode (ops.mulRun a (productRun ops.program as).1).1 = _
    rw [ops.mul_correct, ih]
    rfl

/-- Sum the retained shared-marker coefficients *after* multiplication.
    The result is the source's one-dimensional Taylor array. -/
def readoutRun (ops : RingProgram C) {t J : ℕ}
    (a : Fin t → Fin J → C) : (Fin J → C) × ℕ :=
  SqrtLog.RingProgram.tabulateRun fun z =>
    SqrtLog.RingProgram.sumRun ops (List.ofFn fun u : Fin t => (a u z, 0))

theorem readoutRun_correct [CommRing R] (ops : RepresentedRing C R) {t J : ℕ}
    (a : Fin t → Fin J → C) :
    decodeArray ops.decode (readoutRun ops.program a).1 =
      Dense.readout (decodeArray (decodeArray ops.decode) a) := by
  ext z
  rw [Dense.coeff_readout]
  simp only [decodeArray, readoutRun, SqrtLog.RingProgram.tabulateRun_eq,
    SqrtLog.RingProgram.sumRun_correct, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

/-- Numerical leaf contraction on supplied head-sum codes, in the source's
    marker/Taylor order. Both truncations remain in force until readout. -/
def leafRun (ops : RingProgram C) {t J : ℕ}
    (heads : List (Fin t → Fin J → C)) : (Fin J → C) × ℕ :=
  let product := productRun (truncProgram (truncProgram ops J) t) heads
  let output := readoutRun ops product.1
  (output.1, product.2 + output.2)

theorem leafRun_correct [CommRing R] (ops : RepresentedRing C R) {t J : ℕ}
    (heads : List (Fin t → Fin J → C)) :
    decodeArray ops.decode (leafRun ops.program heads).1 =
      Dense.readout ((heads.map (decodeArray (decodeArray ops.decode))).prod) := by
  rw [leafRun, readoutRun_correct]
  congr 1
  exact productRun_correct (representedTrunc (representedTrunc ops J) t) heads

/-- Indexed heads have the same finite product domain as the original
    `SignatureTupleRun.emittedValue`. The hypothesis is precisely the
    head-code correctness boundary, not an oracle for the final leaf. -/
theorem leafRun_correct_ofFn [CommRing R] (ops : RepresentedRing C R)
    {t J r : ℕ} (heads : Fin r → Fin t → Fin J → C)
    (values : Fin r → Dense R t J)
    (h : ∀ g, decodeArray (decodeArray ops.decode) (heads g) = values g) :
    decodeArray ops.decode (leafRun ops.program (List.ofFn heads)).1 =
      Dense.readout (∏ g : Fin r, values g) := by
  rw [leafRun_correct, List.map_ofFn, List.prod_ofFn]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  exact h g

/-- Specialization to the actual supplied-polynomial ternary model. The
    executable input is model data and paid scalar cache, not a noncomputable
    represented-ring record or a choice of a quotient representative. -/
def modelLeafRun (t : ℕ) {d J : ℕ}
    (a : SqrtLog.RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (heads : List (Fin t → Fin J →
      SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d)) :=
  let prepared := SqrtLog.RingProgram.modelProgramRun t a M cache
  let result := leafRun prepared.1 heads
  (result.1, prepared.2 + result.2)

theorem modelLeafRun_correct (t : ℕ) (ht : 0 < t) {d J : ℕ} (hd : 0 < d)
    (a : SqrtLog.RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (heads : List (Fin t → Fin J →
      SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d)) :
    let ops := SqrtLog.RingProgram.modelRing t ht hd a M cache
    decodeArray ops.decode (modelLeafRun t a M cache heads).1 =
      Dense.readout ((heads.map (decodeArray (decodeArray ops.decode))).prod) := by
  dsimp only
  simp only [modelLeafRun, SqrtLog.RingProgram.modelProgramRun_value]
  rw [← SqrtLog.RingProgram.modelRing_program t ht hd a M cache]
  exact leafRun_correct _ heads

section HeadDictionary

open SqrtLog.MomentsProgram
open TruncatedRingProgram

/-- Direct executable lookup of the original sparse key. Missing coefficients
    use the source zero code; retained zero records need not be removed. -/
def dictionaryCodes {n B d : ℕ}
    (zero : SqrtLog.RingProgram.Code (Word B) d)
    (entries : List (Product.Entry n B d)) (t J : ℕ) :
    Fin t → Fin J → SqrtLog.RingProgram.Code (Word B) d :=
  fun u z => (entries.lookup (⟨u.val, z.val, ∅⟩ : SqrtLog.Squarefree.Index (Fin n))).getD zero

/-- The original sparse fetch is a sum, so first-match lookup is sound
    precisely under the normalized distinct-key invariant. -/
theorem dictionaryCodes_correct {n B d t J : ℕ} [CommRing R]
    (decode : SqrtLog.RingProgram.Code (Word B) d → R)
    (zero : SqrtLog.RingProgram.Code (Word B) d) (hz : decode zero = 0)
    (entries : List (Product.Entry n B d))
    (hn : (SqrtLog.Squarefree.Sparse.keys entries).Nodup) :
    decodeArray (decodeArray decode) (dictionaryCodes zero entries t J) =
      rawValue t J decode entries := by
  ext u z
  rw [rawValue_coeff]
  let key : SqrtLog.Squarefree.Index (Fin n) := ⟨u.val, z.val, ∅⟩
  have hf := SqrtLog.Squarefree.Program.fetch_eq_lookup
    (Dictionary.denoteTable decode entries) key
    (by simpa only [Dictionary.denoteTable_keys] using hn)
  rw [Dictionary.denoteTable_lookup] at hf
  change decode ((entries.lookup key).getD zero) =
    SqrtLog.Squarefree.Sparse.fetch key (Dictionary.denoteTable decode entries)
  cases he : entries.lookup key with
  | none => simpa [he, hz] using hf.symm
  | some x => simpa [he] using hf.symm

/-- Compose the actual normalized head dictionaries using the same
    coefficient program as the dense leaf kernel. -/
def dictionaryLeafRun {n B d t J r : ℕ}
    (ops : RingProgram (SqrtLog.RingProgram.Code (Word B) d))
    (heads : Fin r → List (Product.Entry n B d)) :=
  leafRun ops (List.ofFn (fun g => dictionaryCodes ops.zeroRun.1 (heads g) t J))

/-- Exact source dense head product and additive readout from the actual
    normalized sparse dictionaries. The head rescan producing them remains
    an independent upstream-to-executable obligation. -/
theorem dictionaryLeafRun_correct {n B d t J r : ℕ} [CommRing R]
    (ops : RepresentedRing (SqrtLog.RingProgram.Code (Word B) d) R)
    (heads : Fin r → List (Product.Entry n B d))
    (hn : ∀ g, (SqrtLog.Squarefree.Sparse.keys (heads g)).Nodup) :
    decodeArray ops.decode (dictionaryLeafRun (t := t) (J := J) ops.program heads).1 =
      Dense.readout (∏ g : Fin r, rawValue t J ops.decode (heads g)) := by
  unfold dictionaryLeafRun
  apply leafRun_correct_ofFn
  intro g
  exact dictionaryCodes_correct ops.decode ops.zeroRun.1 ops.zero_correct (heads g) (hn g)

#print axioms dictionaryCodes_correct
#print axioms dictionaryLeafRun_correct

end HeadDictionary

/-- Transparent arithmetic for regression tests. The production specialization
    above uses the original model program instead. -/
def intProgram : RingProgram ℤ where
  zeroRun := (0, 1)
  oneRun := (1, 1)
  addRun a b := (a + b, 1)
  mulRun a b := (a * b, 1)
  negRun a := (-a, 1)

def marker : Fin 2 → Fin 2 → ℤ :=
  fun u z => if u.val = 1 && z.val = 0 then 1 else 0

def onePlusMarker : Fin 2 → Fin 2 → ℤ :=
  fun _ z => if z.val = 0 then 1 else 0

-- Reading each marker separately gives 1, but their product is truncated to 0.
example : List.ofFn (leafRun intProgram [marker, marker]).1 = [0, 0] := by decide
example : List.ofFn (leafRun intProgram [onePlusMarker, onePlusMarker]).1 = [3, 0] := by decide
example : List.ofFn (leafRun intProgram (t := 2) (J := 2) []).1 = [1, 0] := by decide

#eval List.ofFn (leafRun intProgram [marker, marker]).1
#eval List.ofFn (leafRun intProgram [onePlusMarker, onePlusMarker]).1
#eval List.ofFn (leafRun intProgram (t := 2) (J := 2) []).1

#print axioms convolution_correct
#print axioms representedTrunc
#print axioms leafRun_correct
#print axioms leafRun_correct_ofFn
#print axioms modelLeafRun_correct


section RestrictedHead

open OAI OAI.Algorithms.SubexponentialSAT.SqrtLog
open SqrtLog.MomentsProgram TruncatedRingProgram

/-- The source head cursor visits numeric ranks in increasing order.
    The only retained numerical state here is the normalized dictionary.
    Candidate dictionaries are constructed only on accepted ranks. -/
def headScan (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {n d : ℕ}
    (accept : ℕ → Bool)
    (candidate : ℕ → List (Product.Entry n (baseWidth p t) d)) :
    ℕ → List (Product.Entry n (baseWidth p t) d)
  | 0 => []
  | k + 1 =>
    let seed := headScan p t M cache accept candidate k
    if accept k = true then Normalize.run p t M cache (candidate k) seed else seed

/-- Normalization preserves the original sparse key and uniqueness invariants
    at every prefix, not just after the final candidate. -/
theorem headScan_good (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {n d u J : ℕ} (accept : ℕ → Bool)
    (candidate : ℕ → List (Product.Entry n (baseWidth p t) d))
    (N : ℕ)
    (hc : ∀ i < N, accept i = true →
      ∀ x ∈ candidate i, Product.ValidKey (∅ : Finset (Fin n)) u J x.1) :
    Good (∅ : Finset (Fin n)) u J (headScan p t M cache accept candidate N) := by
  induction N with
  | zero => exact Good.nil
  | succ k ih =>
    have hs := ih (fun i hi ha => hc i (Nat.lt_trans hi (Nat.lt_succ_self k)) ha)
    by_cases ha : accept k = true
    · simpa only [headScan, if_pos ha] using
        normalize_good p t M cache (∅ : Finset (Fin n)) u J
          (candidate k) (headScan p t M cache accept candidate k)
          (hc k (Nat.lt_succ_self k) ha) hs
    · simpa only [headScan, if_neg ha] using hs

/-- Exact coefficient-ring meaning of the numeric restricted rescan.
    Candidate validity is needed only for accepted candidates; duplicate
    entries in a candidate are added by the original Normalize.run. -/
theorem headScan_correct (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {n d u J : ℕ} [CommRing R]
    (scalar : ZMod (p ^ t) →+* R) (basis : Fin d → R)
    (accept : ℕ → Bool)
    (candidate : ℕ → List (Product.Entry n (baseWidth p t) d))
    (N : ℕ)
    (hc : ∀ i < N, accept i = true →
      ∀ x ∈ candidate i, Product.ValidKey (∅ : Finset (Fin n)) u J x.1) :
    let f := SqrtLog.RingProgram.denote (SqrtLog.RingProgram.scalarRing p t M cache) scalar basis
    rawValue u J f (headScan p t M cache accept candidate N) =
      ∑ i ∈ Finset.range N, if accept i = true then rawValue u J f (candidate i) else 0 := by
  dsimp only
  induction N with
  | zero => simp [headScan]
  | succ k ih =>
    have hc' : ∀ i < k, accept i = true →
        ∀ x ∈ candidate i, Product.ValidKey (∅ : Finset (Fin n)) u J x.1 :=
      fun i hi ha => hc i (Nat.lt_trans hi (Nat.lt_succ_self k)) ha
    have hs := headScan_good p t M cache accept candidate k hc'
    rw [Finset.sum_range_succ]
    by_cases ha : accept k = true
    · simp only [headScan, if_pos ha]
      rw [normalize_dense p t M cache scalar basis u J (candidate k)
        (headScan p t M cache accept candidate k) hs.nodup, ih hc']
      exact add_comm _ _
    · simp only [headScan, if_neg ha, add_zero]
      exact ih hc'

/-- All stored integer signature rows participate in the gate. E is the
    restriction mask in local head coordinates, not the whole CNF assignment.
    The numeric assignment order is the unchanged upstream equivalence. -/
def restrictedGate {h d : ℕ} (A : Fin d → Fin h → ℤ)
    (representative : Fin (2 ^ h)) (E : Finset (Fin h))
    (i : Fin (2 ^ h)) : Bool :=
  decide (AttainedSignatures.integerKey A i =
      AttainedSignatures.integerKey A representative ∧
    ∀ j : Fin h, j ∈ E → AttainedSignatures.assignmentEquiv h i j = true)

@[simp] theorem restrictedGate_true {h d : ℕ} (A : Fin d → Fin h → ℤ)
    (representative : Fin (2 ^ h)) (E : Finset (Fin h)) (i : Fin (2 ^ h)) :
    restrictedGate A representative E i = true ↔
      AttainedSignatures.integerKey A i =
        AttainedSignatures.integerKey A representative ∧
      ∀ j : Fin h, j ∈ E → AttainedSignatures.assignmentEquiv h i j = true := by
  simp [restrictedGate]

/-- Run the actual finite head-rank range, retaining a zero dictionary on
    empty acceptance. The still-missing factor producer is explicit; it must
    compute specialized source factors, not supply precomputed CNF counts. -/
def restrictedHeadScan (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {h rows n d : ℕ} (A : Fin rows → Fin h → ℤ)
    (representative : Fin (2 ^ h)) (E : Finset (Fin h))
    (candidate : Fin (2 ^ h) → List (Product.Entry n (baseWidth p t) d)) :
    List (Product.Entry n (baseWidth p t) d) :=
  headScan p t M cache
    (fun i => if hi : i < 2 ^ h then restrictedGate A representative E ⟨i, hi⟩ else false)
    (fun i => if hi : i < 2 ^ h then candidate ⟨i, hi⟩ else [])
    (2 ^ h)

theorem restrictedHeadScan_good (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {h rows n d u J : ℕ} (A : Fin rows → Fin h → ℤ)
    (representative : Fin (2 ^ h)) (E : Finset (Fin h))
    (candidate : Fin (2 ^ h) → List (Product.Entry n (baseWidth p t) d))
    (hc : ∀ i, restrictedGate A representative E i = true →
      ∀ x ∈ candidate i, Product.ValidKey (∅ : Finset (Fin n)) u J x.1) :
    Good (∅ : Finset (Fin n)) u J
      (restrictedHeadScan p t M cache A representative E candidate) := by
  unfold restrictedHeadScan
  apply headScan_good
  intro i hi ha
  simp only [dif_pos hi] at ha ⊢
  exact hc ⟨i, hi⟩ ha

theorem restrictedHeadScan_correct (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {h rows n d u J : ℕ} [CommRing R] (scalar : ZMod (p ^ t) →+* R)
    (basis : Fin d → R) (A : Fin rows → Fin h → ℤ)
    (representative : Fin (2 ^ h)) (E : Finset (Fin h))
    (candidate : Fin (2 ^ h) → List (Product.Entry n (baseWidth p t) d))
    (hc : ∀ i, restrictedGate A representative E i = true →
      ∀ x ∈ candidate i, Product.ValidKey (∅ : Finset (Fin n)) u J x.1) :
    let f := SqrtLog.RingProgram.denote (SqrtLog.RingProgram.scalarRing p t M cache) scalar basis
    rawValue u J f (restrictedHeadScan p t M cache A representative E candidate) =
      ∑ i : Fin (2 ^ h),
        if restrictedGate A representative E i = true then rawValue u J f (candidate i) else 0 := by
  dsimp only
  unfold restrictedHeadScan
  rw [headScan_correct p t M cache scalar basis]
  · rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [dif_pos i.isLt]
  · intro i hi ha
    simp only [dif_pos hi] at ha ⊢
    exact hc ⟨i, hi⟩ ha

-- A zero-row signature admits both one-bit candidates until the correction
-- support requires that bit to be true. No SAT assignment enumeration here.
example : restrictedGate (fun (_ : Fin 0) (_ : Fin 1) => (0 : ℤ)) 0 ∅ 0 = true := by decide
example : restrictedGate (fun (_ : Fin 0) (_ : Fin 1) => (0 : ℤ)) 0 ∅ 1 = true := by decide
example : restrictedGate (fun (_ : Fin 0) (_ : Fin 1) => (0 : ℤ)) 0 {0} 0 = false := by decide
example : restrictedGate (fun (_ : Fin 0) (_ : Fin 1) => (0 : ℤ)) 0 {0} 1 = true := by decide
-- Nonzero signature row must distinguish the two ranks.
example : restrictedGate (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℤ)) 0 ∅ 1 = false := by decide

#print axioms headScan_good
#print axioms headScan_correct
#print axioms restrictedGate_true
#print axioms restrictedHeadScan_good
#print axioms restrictedHeadScan_correct

end RestrictedHead


section SpecializedFactors

open OAI OAI.Algorithms.SubexponentialSAT.SqrtLog
open SqrtLog.LeafProgram HashCircuitProgram HashCircuitProgram.Native
open IdempotentApplyProgram.Steps MomentsProgram TruncatedRingProgram

abbrev FactorRaw (p t n d : ℕ) := List (Product.Entry n (baseWidth p t) d)

/-- The source's specialization is performed before any factor multiplication.
    Duplicate origin keys are summed, not discarded. -/
def specializeIncidence (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {n d : ℕ} (U : Finset (Fin n)) (source : FactorRaw p t n d) :
    FactorRaw p t n d :=
  Normalize.run p t M cache (HeadEvaluation.specializeEntries U source) []

theorem specializeIncidence_good (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {n d u J : ℕ} (U : Finset (Fin n)) (source : FactorRaw p t n d)
    (hs : ∀ a ∈ source, Product.ValidKey Finset.univ u J a.1) :
    TruncatedRingProgram.Good ∅ u J (specializeIncidence p t M cache U source) := by
  exact TruncatedRingProgram.normalize_good p t M cache ∅ u J _
    [] (QueryProducerSpace.specialized_valid U source hs) TruncatedRingProgram.Good.nil

theorem specializeIncidence_correct (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : SqrtLog.RingProgram.ScalarCache p t)
    {n d : ℕ} [CommRing R] (scalar : ZMod (p ^ t) →+* R) (basis : Fin d → R)
    (u J : ℕ) (U : Finset (Fin n)) (source : FactorRaw p t n d) :
    let f := SqrtLog.RingProgram.denote (SqrtLog.RingProgram.scalarRing p t M cache) scalar basis
    TruncatedRingProgram.rawValue u J f (specializeIncidence p t M cache U source) =
      Dense.ofPolynomial u J (Moments.jetEval
        (fun v => if v ∈ U then (1 : R) else 0)
        (by intro v; split <;> simp) (TruncatedRingProgram.rawDenote f source)) :=
  QueryProducerSpace.normalized_specialization_dense p t M cache scalar basis u J U source

/-- The source dispatch distinguishes hash indicators, the marked clause,
    and neutral factor IDs. Expanded hash rows and idempotent digits are
    original upstream types, not replacement Boolean truth tables. -/
inductive FactorKind (p t n d : ℕ) where
  | hash (ws : List (Row.WeightedClause n (baseWidth p t) d))
      (digits : List (IdempotentApplyProgram.Triple (SqrtLog.RingProgram.ScalarCode p t)))
  | marked (ls : List (SAT.Literal (Fin n)))
  | neutral

/-- Input incidence records are already specialized, as in the actual
    FactorTableNative path. The original arithmetic is reused directly. -/
def factorRun {p t n d : ℕ} [Fact p.Prime]
    (ctx : Context p t n d)
    (minus : SqrtLog.RingProgram.Code (Word (baseWidth p t)) d)
    (one : FactorRaw p t n d) (incidence : Fin n → FactorRaw p t n d) :
    FactorKind p t n d → FactorRaw p t n d
  | .hash ws digits => Indicator.result ctx minus one incidence ws digits
  | .marked ls => FactorServices.clauseResult ctx minus one incidence ls
  | .neutral => one

theorem factorRun_good {p t n d : ℕ} [Fact p.Prime]
    (ctx : Context p t n d) (hu : 0 < ctx.u) (hJ : 0 < ctx.J)
    (minus : SqrtLog.RingProgram.Code (Word (baseWidth p t)) d)
    (one : FactorRaw p t n d) (incidence : Fin n → FactorRaw p t n d)
    (hone : TruncatedRingProgram.Good ∅ ctx.u ctx.J one)
    (hi : ∀ v, TruncatedRingProgram.Good ∅ ctx.u ctx.J (incidence v))
    (kind : FactorKind p t n d) :
    TruncatedRingProgram.Good ∅ ctx.u ctx.J (factorRun ctx minus one incidence kind) := by
  have ho : NativeSemantics.Good ∅ ctx.u ctx.J one := ⟨hone.valid, hone.nodup⟩
  have hv (v : Fin n) : NativeSemantics.Good ∅ ctx.u ctx.J (incidence v) :=
    ⟨(hi v).valid, (hi v).nodup⟩
  cases kind with
  | hash ws digits =>
    have h := FactorEvaluationSpace.result_good ctx hu hJ minus one incidence ho hv ws digits
    exact ⟨h.valid, h.nodup⟩
  | marked ls =>
    have h := FactorEvaluationSpace.clauseResult_good ctx minus one incidence ho hv ls
    exact ⟨h.valid, h.nodup⟩
  | neutral => exact hone

/-- Fold the selected factors using the original empty-support Product.run.
    Each factor has its own incidence generator; only the accumulated product
    crosses the recursive boundary. This is the numerical candidate consumed
    by the restricted head scan, given actual factor inputs. -/
def factorProductRun {p t n d : ℕ} [Fact p.Prime]
    (ctx : Context p t n d)
    (minus : SqrtLog.RingProgram.Code (Word (baseWidth p t)) d)
    (one : FactorRaw p t n d)
    (incidence : ℕ → Fin n → FactorRaw p t n d)
    (kind : ℕ → FactorKind p t n d) :
    List ℕ → FactorRaw p t n d
  | [] => one
  | id :: ids => Product.run p t ctx.modulus ctx.cache ctx.table ctx.u ctx.J
      (factorRun ctx minus one (incidence id) (kind id))
      (factorProductRun ctx minus one incidence kind ids) []

theorem factorProductRun_good {p t n d : ℕ} [Fact p.Prime]
    (ctx : Context p t n d) (hu : 0 < ctx.u) (hJ : 0 < ctx.J)
    (minus : SqrtLog.RingProgram.Code (Word (baseWidth p t)) d)
    (one : FactorRaw p t n d)
    (incidence : ℕ → Fin n → FactorRaw p t n d)
    (kind : ℕ → FactorKind p t n d)
    (hone : TruncatedRingProgram.Good ∅ ctx.u ctx.J one)
    (hi : ∀ id v, TruncatedRingProgram.Good ∅ ctx.u ctx.J (incidence id v))
    (ids : List ℕ) :
    TruncatedRingProgram.Good ∅ ctx.u ctx.J
      (factorProductRun ctx minus one incidence kind ids) := by
  induction ids with
  | nil => exact hone
  | cons id ids ih =>
    exact TruncatedRingProgram.product_good p t ctx.modulus ctx.cache ctx.table ∅ ctx.u ctx.J
      _ _ (factorRun_good ctx hu hJ minus one (incidence id) hone (hi id) (kind id)) ih

/-- The product recurrence has exactly the decoded product semantics of the
    executed native factor arithmetic. The interpretation of each source
    factor and construction of its incidence rows are separate obligations. -/
theorem factorProductRun_correct {p t n d : ℕ} [Fact p.Prime] [CommRing R]
    (ctx : Context p t n d)
    (scalar : ZMod (p ^ t) →+* R) (basis : Fin d → R)
    (htable : ∀ i j, basis i * basis j =
      ∑ k, scalar (wordValue p t (ctx.table i j k)) * basis k)
    (minus : SqrtLog.RingProgram.Code (Word (baseWidth p t)) d)
    (one : FactorRaw p t n d)
    (incidence : ℕ → Fin n → FactorRaw p t n d)
    (kind : ℕ → FactorKind p t n d)
    (hone : TruncatedRingProgram.rawValue ctx.u ctx.J
      (SqrtLog.RingProgram.denote
        (SqrtLog.RingProgram.scalarRing p t ctx.modulus ctx.cache) scalar basis) one = 1)
    (ids : List ℕ) :
    let f := SqrtLog.RingProgram.denote
      (SqrtLog.RingProgram.scalarRing p t ctx.modulus ctx.cache) scalar basis
    TruncatedRingProgram.rawValue ctx.u ctx.J f
      (factorProductRun ctx minus one incidence kind ids) =
      (ids.map fun id => TruncatedRingProgram.rawValue ctx.u ctx.J f
        (factorRun ctx minus one (incidence id) (kind id))).prod := by
  dsimp only
  induction ids with
  | nil => exact hone
  | cons id ids ih =>
    rw [factorProductRun, TruncatedRingProgram.product_dense p t ctx.modulus ctx.cache
      scalar basis ctx.table htable ctx.u ctx.J, ih]
    rfl

#print axioms specializeIncidence_good
#print axioms specializeIncidence_correct
#print axioms factorRun_good
#print axioms factorProductRun_good
#print axioms factorProductRun_correct


/-- Compute the baseline and emitted incidence dictionary from paired
    polynomial rows, then immediately specialize the shared correction. -/
def lowIncidenceRun (t : ℕ) {d : ℕ} (model : RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (J N : ℕ) (theta : DensePolynomialProgram.Coeff (baseWidth 3 t) d)
    (rows : List (DensePolynomialProgram.Fixed.Array (baseWidth 3 t) d N × Bool))
    (U : Finset (Fin rows.length)) : FactorRaw 3 t rows.length d :=
  specializeIncidence 3 t M cache U
    (QueryProducerSpace.emittedSource t model M cache J N theta rows)

/-- The actual emitter supplies valid origin and singleton keys. -/
theorem lowIncidenceRun_good (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d)
    (model : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (u J N : ℕ) (hu : 0 < u) (hJ : 0 < J)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 t) d)
    (rows : List (DensePolynomialProgram.Fixed.Array (baseWidth 3 t) d N × Bool))
    (U : Finset (Fin rows.length)) :
    TruncatedRingProgram.Good ∅ u J (lowIncidenceRun t model M cache J N theta rows U) := by
  unfold lowIncidenceRun
  apply specializeIncidence_good
  unfold QueryProducerSpace.emittedSource
  let ops := SqrtLog.RingProgram.modelRing t ht hd model M cache
  simpa only [ops, SqrtLog.RingProgram.modelRing_program] using
    (QueryProducerSpace.incidence_valid ops u J hu hJ theta
      (PerturbationBetaProgram.runValue t model M cache theta
        (PerturbationAssembly.pairedRows rows))
      (fun v : Fin rows.length => rows[v].1.val))

/-- Exact incidence-jet semantics, including the computed baseline. -/
theorem lowIncidenceRun_correct (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d)
    (model : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (u J N : ℕ) (hu : 0 < u) (hJ : 0 < J)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 t) d)
    (rows : List (DensePolynomialProgram.Fixed.Array (baseWidth 3 t) d N × Bool))
    (U : Finset (Fin rows.length)) :
    let ops := SqrtLog.RingProgram.modelRing t ht hd model M cache
    let beta := PerturbationBetaProgram.runValue t model M cache theta
      (PerturbationAssembly.pairedRows rows)
    TruncatedRingProgram.rawValue u J ops.decode
      (lowIncidenceRun t model M cache J N theta rows U) =
      Dense.ofPolynomial u J (Moments.jetEval
        (fun v => if v ∈ U then (1 : model.O t) else 0)
        (by intro v; split <;> simp)
        (Moments.incidenceJet
          (fun v : Fin rows.length => PerturbationProgram.polynomial ops (rows[v].1.val))
          (ops.decode theta) (ops.decode beta))) := by
  simpa only [lowIncidenceRun, specializeIncidence, QueryProducerSpace.emittedSource,
    SqrtLog.RingProgram.modelRing_program] using
    (QueryProducerSpace.normalized_incidence_dense t ht hd model M cache u J hu hJ U theta
      (PerturbationBetaProgram.runValue t model M cache theta
        (PerturbationAssembly.pairedRows rows))
      (fun v : Fin rows.length => rows[v].1.val))

/-- Bound retained dictionary entries, not peak runtime allocation. -/
theorem lowIncidenceRun_length_le (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d)
    (model : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (u J N : ℕ) (hu : 0 < u) (hJ : 0 < J)
    (theta : DensePolynomialProgram.Coeff (baseWidth 3 t) d)
    (rows : List (DensePolynomialProgram.Fixed.Array (baseWidth 3 t) d N × Bool))
    (U : Finset (Fin rows.length)) :
    (lowIncidenceRun t model M cache J N theta rows U).length ≤ u * J :=
  TruncatedRingProgram.empty_length_le
    (lowIncidenceRun_good t ht hd model M cache u J N hu hJ theta rows U)

/-- The high-variable branch retains a fixed Boolean ring code. -/
def highIncidenceRun {t n d : ℕ} (u J : ℕ)
    (c : SqrtLog.RingProgram.Code (Word (baseWidth 3 t)) d) :
    FactorRaw 3 t n d :=
  SqrtLog.Squarefree.Sparse.constant u J c

/-- Constant keys respect both truncation bounds. -/
theorem highIncidenceRun_good {t n d : ℕ} (u J : ℕ)
    (c : SqrtLog.RingProgram.Code (Word (baseWidth 3 t)) d) :
    TruncatedRingProgram.Good ∅ u J (highIncidenceRun (n := n) u J c) :=
  TruncatedRingProgram.constant_good u J c

#print axioms lowIncidenceRun_good
#print axioms lowIncidenceRun_correct
#print axioms lowIncidenceRun_length_le
#print axioms highIncidenceRun_good

end SpecializedFactors


section SourceRows

open OAI.Algorithms.SubexponentialSAT
open SqrtLog LayoutProgram Subexp.ConstructivePacking MulticolorTypes
open SubexpSymbolicCost SubexpTaylorExecution SubexpRepresentedRows

/-- Use the original local row circuit and its computed node cache. -/
def localSourceRun {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (u y : UniversalType r Q 1) :=
  LayoutProgram.sourceCode (SqrtLog.RingProgram.modelProgram p.t p.model p.modulus p.cache)
    p.nodeCache p.integerWord p.invDenom p.aWord.length p.R u 0 y

/-- The native cache identities discharge every interpolation-node premise. -/
theorem localSourceRun_correct {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (u y : UniversalType r Q 1) :
    (mapCode p.ops.decode (localSourceRun p u y)).denote = p.rows u y := by
  unfold localSourceRun SourceBank.Parameters.rows
  rw [← SqrtLog.RingProgram.modelRing_program p.t p.ht p.hd p.model p.modulus p.cache]
  exact LayoutProgram.sourceCode_decode p.ops p.integerWord p.hinteger p.denom p.invDenom
    p.hinv p.nodeCache (p.model.nodeUnits p.t Q p.ht p.hfield)
    (SourceCache.native_node p.t p.ht p.hd p.model p.modulus p.cache p.minusOne p.hfield)
    (SourceCache.native_inverse p.t p.ht p.hd p.model p.modulus p.cache
      p.minusOne p.hminus p.hfield)
    (SourceCache.native_difference p.t p.ht p.hd p.model p.modulus p.cache
      p.minusOne p.hminus p.hfield)
    p.aWord.length p.R u 0 y

/-- Total packed entries use the original uncovered-identity and block
    membership branches, including out-of-range zero entries. -/
def packedSourceRun {r Q d D : ℕ} (p : SourceBank.Parameters r Q d)
    (P : PackingData (Fin D) (UniversalType r Q 1)) (row col : ℕ) :=
  let ops := SqrtLog.RingProgram.modelProgram p.t p.model p.modulus p.cache
  if hr : row < D then
    if hc : col < D then
      LayoutProgram.packedCode ops P (localSourceRun p) ⟨row, hr⟩ ⟨col, hc⟩
    else .constant ops.zeroRun.1
  else .constant ops.zeroRun.1

theorem packedSourceRun_correct {r Q d D : ℕ} (p : SourceBank.Parameters r Q d)
    (P : PackingData (Fin D) (UniversalType r Q 1)) (row col : ℕ) :
    (mapCode p.ops.decode (packedSourceRun p P row col)).denote =
      LayoutSourceRowsProgram.totalPackedSource p P row col := by
  by_cases hr : row < D
  · by_cases hc : col < D
    · simp only [packedSourceRun, LayoutSourceRowsProgram.totalPackedSource,
        LayoutSourceRowsProgram.packedSourceValue, dif_pos hr, dif_pos hc]
      rw [LayoutProgram.packedValue_eq]
      exact LayoutProgram.packedCode_decode p.ops P (localSourceRun p) p.rows
        (localSourceRun_correct p) ⟨row, hr⟩ ⟨col, hc⟩
    · simp only [packedSourceRun, LayoutSourceRowsProgram.totalPackedSource,
        LayoutSourceRowsProgram.packedSourceValue, dif_pos hr, dif_neg hc]
      change Polynomial.C (p.ops.decode p.ops.zeroRun.1) = 0
      rw [p.ops.zero_correct, Polynomial.C_0]
  · simp only [packedSourceRun, LayoutSourceRowsProgram.totalPackedSource, dif_neg hr]
    change Polynomial.C (p.ops.decode p.ops.zeroRun.1) = 0
    rw [p.ops.zero_correct, Polynomial.C_0]

/-- The original finite source-row code uses the incidence lookup and the
    original owner-fiber enumeration. -/
def sourceRowCodeRun {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :=
  let ops := SqrtLog.RingProgram.modelProgram p.t p.model p.modulus p.cache
  if (literal, ambient + factor) ∈ ps then
    sumCode ops.zeroRun.1
      ((LayoutOwnerFiberProgram.fiberIndices owner 0 ps).map
        (packedSourceRun p P (ps.idxOf (literal, ambient + factor))))
  else .constant ops.zeroRun.1

/-- Decode the finite sum of packed source entries in its original order. -/
private theorem packedSourceSum_correct {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (row : ℕ) (ids : List ℕ) :
    (mapCode p.ops.decode
      (sumCode p.ops.zeroRun.1 (ids.map (packedSourceRun p P row)))).denote =
      (ids.map (LayoutSourceRowsProgram.totalPackedSource p P row)).sum := by
  induction ids with
  | nil =>
    simp [sumCode, mapCode, SubexpRowInterpolation.PolynomialCode.denote,
      p.ops.zero_correct]
  | cons i ids ih =>
    simp only [List.map_cons, sumCode, List.foldr_cons, mapCode,
      SubexpRowInterpolation.PolynomialCode.denote, List.sum_cons]
    rw [packedSourceRun_correct]
    exact congrArg (fun x => LayoutSourceRowsProgram.totalPackedSource p P row i + x) ih

/-- The constructed expression denotes the exact upstream sourceRowFamily. -/
theorem sourceRowCodeRun_correct {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    (mapCode p.ops.decode (sourceRowCodeRun p ps P ambient factor literal owner)).denote =
      LayoutSourceRowsProgram.sourceRowFamily ps ambient factor literal
        (LayoutSourceRowsProgram.totalPackedSource p P) owner := by
  by_cases h : (literal, ambient + factor) ∈ ps
  · simp only [sourceRowCodeRun, LayoutSourceRowsProgram.sourceRowFamily,
      if_pos h, LayoutSourceRowsProgram.ownerSum]
    exact packedSourceSum_correct p ps P (ps.idxOf (literal, ambient + factor))
      (LayoutOwnerFiberProgram.fiberIndices owner 0 ps)
  · simp only [sourceRowCodeRun, LayoutSourceRowsProgram.sourceRowFamily, if_neg h]
    change Polynomial.C (p.ops.decode p.ops.zeroRun.1) = 0
    rw [p.ops.zero_correct, Polynomial.C_0]

/-- Compile one source row at a time, with no complete packed matrix
    materialized; read exactly the degree-bounded coefficient range. -/
def coefficientRowRun {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    List (DensePolynomialProgram.Coeff (baseWidth 3 p.t) d) :=
  let ops := SqrtLog.RingProgram.modelProgram p.t p.model p.modulus p.cache
  let coefficients :=
    (compileCodeProgram ops (sourceRowCodeRun p ps P ambient factor literal owner)).1
  List.ofFn (fun i : Fin (p.R+1) => (readProgram ops.zeroRun.1 coefficients i.val).1)

/-- The emitted dense row is always of the original fixed width. -/
theorem coefficientRowRun_length {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    (coefficientRowRun p ps P ambient factor literal owner).length = p.R+1 := by
  simp [coefficientRowRun]

/-- Every retained coefficient equals the corresponding coefficient of the
    upstream polynomial, with no assumption about the supplied row values. -/
theorem coefficientRowRun_correct {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) (i : Fin (p.R+1)) :
    p.ops.decode ((coefficientRowRun p ps P ambient factor literal owner)[i.val]'(
      by rw [coefficientRowRun_length]; exact i.isLt)) =
      (LayoutSourceRowsProgram.sourceRowFamily ps ambient factor literal
        (LayoutSourceRowsProgram.totalPackedSource p P) owner).coeff i.val := by
  let code := sourceRowCodeRun p ps P ambient factor literal owner
  simp only [coefficientRowRun, List.getElem_ofFn]
  change p.ops.decode
      (readProgram p.ops.zeroRun.1 (compileCodeProgram p.ops.program code).1 i.val).1 = _
  rw [readProgram_coeff p.ops _ p.ops.zero_correct, compileCodeProgram_denote,
    sourceRowCodeRun_correct]

/-- No coefficients are lost outside the fixed width: the upstream source
    family has degree at most R. -/
theorem sourceRowFamily_degree_bound {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    (LayoutSourceRowsProgram.sourceRowFamily ps ambient factor literal
      (LayoutSourceRowsProgram.totalPackedSource p P) owner).natDegree ≤ p.R :=
  LayoutSourceRowsProgram.sourceRowFamily_degree ps ambient factor literal
    (LayoutSourceRowsProgram.totalPackedSource p P) owner p.R
    (LayoutSourceRowsProgram.totalPackedSource_degree p P)

/-- The complete coordinate family is directly consumable by lowIncidenceRun.
    The fixed-width witness is checked by the length theorem, not chosen. -/
def pairedCoefficientRows {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal : ℕ) (assignment : Fin ambient → Bool) :
    List (DensePolynomialProgram.Fixed.Array (baseWidth 3 p.t) d (p.R+1) × Bool) :=
  List.ofFn fun owner : Fin ambient =>
    (⟨coefficientRowRun p ps P ambient factor literal owner.val,
      coefficientRowRun_length p ps P ambient factor literal owner.val⟩, assignment owner)

#print axioms localSourceRun_correct
#print axioms packedSourceRun_correct
#print axioms coefficientRowRun_length
#print axioms sourceRowCodeRun_correct
#print axioms coefficientRowRun_correct
#print axioms sourceRowFamily_degree_bound

end SourceRows


section SourceProduct

open OAI.Algorithms.SubexponentialSAT SqrtLog LayoutProgram
open SqrtLog.LeafProgram HashCircuitProgram HashCircuitProgram.Native
open IdempotentApplyProgram.Steps MomentsProgram

/-- The list enumerates every ambient coordinate exactly once. -/
theorem pairedCoefficientRows_length {r Q d : ℕ} (q : Factor.Spec r Q n d)
    (f j : ℕ) (x : Fin n → Bool) :
    (pairedCoefficientRows q.p q.ps q.packing n f j x).length = n := by
  simp [pairedCoefficientRows]

/-- Proof-only index transport; the coefficient list itself is unchanged. -/
def reindexFactorRaw {t m n d : ℕ} (h : m = n)
    (xs : FactorRaw 3 t m d) : FactorRaw 3 t n d :=
  cast (congrArg (fun k => FactorRaw 3 t k d) h) xs

theorem reindexFactorRaw_good {t m n d u J : ℕ} (h : m = n)
    (xs : FactorRaw 3 t m d) (hx : TruncatedRingProgram.Good ∅ u J xs) :
    TruncatedRingProgram.Good ∅ u J (reindexFactorRaw h xs) := by
  cases h
  exact hx

/-- Construct the actual numerical context, without referring to the
    noncomputable semantic context definition in the executable path. -/
def sourceContextRun {r Q n d : ℕ} (q : Factor.Spec r Q n d) :
    Context 3 q.p.t n d :=
  ⟨q.p.modulus, q.p.cache, q.p.hz,
    HornerProgram.modelTable q.p.t q.p.model q.p.modulus q.p.cache,
    q.u, q.J, q.width, q.widthLength⟩

theorem sourceContextRun_eq {r Q n d : ℕ} (q : Factor.Spec r Q n d) :
    sourceContextRun q = q.ctx := rfl

/-- Use the same dispatch precedence as Factor.Spec.value: hash IDs,
    then the optional marked clause, then the neutral branch. -/
def sourceFactorKind {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (f : ℕ) : FactorKind 3 q.p.t n d :=
  if h : f < q.rows.length then
    .hash (HashInputProgram.Expansion.weightedRow q.p.t d q.source q.rows[f]) q.digits
  else if q.marked && decide (f = q.rows.length) then
    .marked q.markedClause
  else .neutral

/-- High incidences are constants. Low incidences use the original packed
    polynomial rows and the shared correction mask. The assignment includes
    the fixed high bits; it is the entire assembled ambient assignment. -/
def sourceIncidenceRun {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (f : ℕ) (j : Fin n) :
    FactorRaw 3 q.p.t n d :=
  let ops := SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache
  if j ∈ H then
    highIncidenceRun q.u q.J (if x j then ops.oneRun.1 else ops.zeroRun.1)
  else
    let rows := pairedCoefficientRows q.p q.ps q.packing n f j.val x
    let h : rows.length = n := pairedCoefficientRows_length q f j.val x
    let correction : Finset (Fin rows.length) :=
      cast (congrArg (fun k => Finset (Fin k)) h.symm) U
    reindexFactorRaw h
      (lowIncidenceRun q.p.t q.p.model q.p.modulus q.p.cache
        q.J (q.p.R+1) q.theta rows correction)

theorem sourceIncidenceRun_good {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (f : ℕ) (j : Fin n) :
    TruncatedRingProgram.Good ∅ q.u q.J (sourceIncidenceRun q H U x f j) := by
  by_cases hj : j ∈ H
  · simp only [sourceIncidenceRun, if_pos hj]
    apply highIncidenceRun_good
  · simp only [sourceIncidenceRun, if_neg hj]
    apply reindexFactorRaw_good
    exact lowIncidenceRun_good q.p.t q.p.ht q.p.hd q.p.model q.p.modulus q.p.cache
      q.u q.J (q.p.R+1) q.hu q.hJ q.theta _ _

/-- One candidate's actual selected-factor product, without supplied
    incidence dictionaries, expanded hash rows or idempotent digit arrays. -/
def sourceProductRun {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (ids : List ℕ) :
    FactorRaw 3 q.p.t n d :=
  let ops := SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache
  let one := highIncidenceRun (n := n) q.u q.J ops.oneRun.1
  factorProductRun (sourceContextRun q) q.minus one
    (sourceIncidenceRun q H U x) (sourceFactorKind q) ids

/-- Every selected-factor product retains an empty-support dictionary. -/
theorem sourceProductRun_good {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (ids : List ℕ) :
    TruncatedRingProgram.Good ∅ q.u q.J (sourceProductRun q H U x ids) := by
  let ops := SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache
  let one := highIncidenceRun (n := n) q.u q.J ops.oneRun.1
  have hone : TruncatedRingProgram.Good ∅ (sourceContextRun q).u (sourceContextRun q).J one :=
    highIncidenceRun_good _ _ _
  exact factorProductRun_good (sourceContextRun q) q.hu q.hJ q.minus one
    (sourceIncidenceRun q H U x) (sourceFactorKind q) hone
    (sourceIncidenceRun_good q H U x) ids

/-- Candidate dictionary capacity remains independent of the number of
    selected factors. This is not a time or peak-memory bound. -/
theorem sourceProductRun_length_le {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (x : Fin n → Bool) (ids : List ℕ) :
    (sourceProductRun q H U x ids).length ≤ q.u * q.J :=
  TruncatedRingProgram.empty_length_le (sourceProductRun_good q H U x ids)

#print axioms pairedCoefficientRows_length
#print axioms reindexFactorRaw_good
#print axioms sourceContextRun_eq
#print axioms sourceIncidenceRun_good
#print axioms sourceProductRun_good
#print axioms sourceProductRun_length_le

end SourceProduct


section SourceHeadLeaf

open SqrtLog SqrtLog.LeafProgram MomentsProgram TruncatedRingProgram

/-- One head uses the original restricted rank scan and the constructed
    selected-factor evaluator. Assignment assembly is an explicit input. -/
def sourceHeadRun {r Q n d h rows : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (A : Fin rows → Fin h → ℤ)
    (rep : Fin (2 ^ h)) (E : Finset (Fin h))
    (assignment : Fin (2 ^ h) → Fin n → Bool) (ids : List ℕ) :
    FactorRaw 3 q.p.t n d :=
  restrictedHeadScan 3 q.p.t q.p.modulus q.p.cache A rep E
    (fun i => sourceProductRun q H U (assignment i) ids)

/-- No validity witness is supplied for an individual candidate dictionary. -/
theorem sourceHeadRun_good {r Q n d h rows : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (A : Fin rows → Fin h → ℤ)
    (rep : Fin (2 ^ h)) (E : Finset (Fin h))
    (assignment : Fin (2 ^ h) → Fin n → Bool) (ids : List ℕ) :
    Good ∅ q.u q.J (sourceHeadRun q H U A rep E assignment ids) := by
  unfold sourceHeadRun
  apply restrictedHeadScan_good
  intro i _ a ha
  exact (sourceProductRun_good q H U (assignment i) ids).valid a ha

/-- Exact sum of the computed candidate values, before identifying each
    candidate with the original source polynomial semantics. -/
theorem sourceHeadRun_correct {r Q n d h rows : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (A : Fin rows → Fin h → ℤ)
    (rep : Fin (2 ^ h)) (E : Finset (Fin h))
    (assignment : Fin (2 ^ h) → Fin n → Bool) (ids : List ℕ) :
    rawValue q.u q.J q.p.ops.decode (sourceHeadRun q H U A rep E assignment ids) =
      ∑ i : Fin (2 ^ h), if restrictedGate A rep E i = true then
        rawValue q.u q.J q.p.ops.decode (sourceProductRun q H U (assignment i) ids)
        else 0 := by
  exact restrictedHeadScan_correct 3 q.p.t q.p.modulus q.p.cache
    (LiftRing.of (q.p.model.F q.p.t)) (RingBasis.basis (q.p.model.F q.p.t))
    A rep E (fun i => sourceProductRun q H U (assignment i) ids)
    (fun i _ => (sourceProductRun_good q H U (assignment i) ids).valid)

/-- Heterogeneous head dimensions are retained, not padded to a common
    assignment universe. The marker readout follows the full head product. -/
def sourceLeafRun {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (h rows : Fin r → ℕ)
    (A : (g : Fin r) → Fin (rows g) → Fin (h g) → ℤ)
    (rep : (g : Fin r) → Fin (2 ^ h g))
    (E : (g : Fin r) → Finset (Fin (h g)))
    (assignment : (g : Fin r) → Fin (2 ^ h g) → Fin n → Bool)
    (ids : Fin r → List ℕ) :=
  dictionaryLeafRun (t := q.u) (J := q.J)
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache)
    (fun g => sourceHeadRun q H U (A g) (rep g) (E g) (assignment g) (ids g))

/-- Composed numerical head/leaf equality. This theorem intentionally does
    not assert correspondence of supplied coordinates with emittedRepresentatives. -/
theorem sourceLeafRun_correct {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H U : Finset (Fin n)) (h rows : Fin r → ℕ)
    (A : (g : Fin r) → Fin (rows g) → Fin (h g) → ℤ)
    (rep : (g : Fin r) → Fin (2 ^ h g))
    (E : (g : Fin r) → Finset (Fin (h g)))
    (assignment : (g : Fin r) → Fin (2 ^ h g) → Fin n → Bool)
    (ids : Fin r → List ℕ) :
    decodeArray q.p.ops.decode (sourceLeafRun q H U h rows A rep E assignment ids).1 =
      Dense.readout (∏ g : Fin r, ∑ i : Fin (2 ^ h g),
        if restrictedGate (A g) (rep g) (E g) i = true then
          rawValue q.u q.J q.p.ops.decode (sourceProductRun q H U (assignment g i) (ids g))
        else 0) := by
  unfold sourceLeafRun
  calc
    _ = Dense.readout (∏ g : Fin r,
        rawValue q.u q.J q.p.ops.decode
          (sourceHeadRun q H U (A g) (rep g) (E g) (assignment g) (ids g))) :=
      dictionaryLeafRun_correct q.p.ops _
        (fun g => (sourceHeadRun_good q H U (A g) (rep g) (E g)
          (assignment g) (ids g)).nodup)
    _ = _ := by
      simp_rw [sourceHeadRun_correct]

#print axioms sourceHeadRun_good
#print axioms sourceHeadRun_correct
#print axioms sourceLeafRun_correct

end SourceHeadLeaf


section SourceCorrespondence

open SqrtLog LayoutProgram Subexp.ConstructivePacking MulticolorTypes
open MomentsProgram

private theorem coeffList_get {A : Type*} [CommRing A] (xs : List A)
    (j : ℕ) (hj : j < xs.length) : PolynomialAlgorithm.coeff xs j = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (by simpa using hj)

/-- Upgrade the qualified coefficient theorem to equality of entire source
    polynomials. The source degree bound handles all omitted coefficients. -/
theorem coefficientRowRun_polynomial {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    PerturbationProgram.polynomial p.ops
      (coefficientRowRun p ps P ambient factor literal owner) =
      LayoutSourceRowsProgram.sourceRowFamily ps ambient factor literal
        (LayoutSourceRowsProgram.totalPackedSource p P) owner := by
  ext j
  rw [PerturbationProgram.polynomial, PolynomialAlgorithm.coeff_denote]
  by_cases hj : j < p.R+1
  · rw [coeffList_get _ j (by
      simp [SubexpDensePolynomial.decodeList, coefficientRowRun_length, hj])]
    simpa [SubexpDensePolynomial.decodeList] using
      coefficientRowRun_correct p ps P ambient factor literal owner ⟨j, hj⟩
  · rw [PolynomialAlgorithm.coeff_eq_zero_of_length_le _ j (by
      simp [SubexpDensePolynomial.decodeList, coefficientRowRun_length]
      omega)]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hb := sourceRowFamily_degree_bound p ps P ambient factor literal owner
    omega

/-- The generated row/assignment pairs instantiate the original
    nativeStored_fixed_rows theorem with no supplied polynomial witness. -/
theorem pairedCoefficientRows_incidence {r Q n d : ℕ} (q : LeafProgram.Factor.Spec r Q n d)
    (f j : ℕ) (x : Fin n → Bool) :
    let rows := pairedCoefficientRows q.p q.ps q.packing n f j x
    let h := pairedCoefficientRows_length q f j x
    PerturbationAssembly.castJet h
      (PerturbationAssembly.nativeStored q.p.t q.p.ht q.p.hd q.p.model q.p.modulus
        q.p.cache q.u q.J (q.p.R+1) q.hu q.hJ q.theta rows).denote =
      Squarefree.canonical q.u q.J (Moments.incidenceJet
        (PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n f j)
        (q.p.ops.decode q.theta)
        (∑ v : Fin n,
          (PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n f j v).eval
            (q.p.ops.decode q.theta) * (if x v then 1 else 0))) := by
  dsimp only
  apply PerturbationAssembly.nativeStored_fixed_rows
  · intro i
    change PerturbationProgram.polynomial q.p.ops
      ((pairedCoefficientRows q.p q.ps q.packing n f j x)[i.val]'i.isLt).1.val =
      LayoutSourceRowsProgram.sourceRowFamily q.ps n f j
        (LayoutSourceRowsProgram.totalPackedSource q.p q.packing) i.val
    simp only [pairedCoefficientRows, List.getElem_ofFn]
    exact coefficientRowRun_polynomial q.p q.ps q.packing n f j i.val
  · intro i
    change ((pairedCoefficientRows q.p q.ps q.packing n f j x)[i.val]'i.isLt).2 =
      x (Fin.cast (pairedCoefficientRows_length q f j x) i)
    simp only [pairedCoefficientRows, List.getElem_ofFn]
    rfl

#print axioms coefficientRowRun_polynomial
#print axioms pairedCoefficientRows_incidence

end SourceCorrespondence


section SpecializedSourceCorrespondence

open SqrtLog LayoutProgram MomentsProgram TruncatedRingProgram
open SqrtLog.LeafProgram

/-- Specialization after equal-dimension transport preserves the entire
    canonical jet, not just its bounded dense readout. -/
theorem specializeIncidence_transport_raw (t : ℕ)
    (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    {m n d : ℕ} [CommRing R] (scalar : ZMod (3^t) →+* R) (basis : Fin d → R)
    (u J : ℕ) (mask : List Bool) (h : m = n) (source : FactorRaw 3 t m d)
    (jet : Squarefree.Jet (Fin n) R)
    (hs : PerturbationAssembly.castJet h
      (rawDenote (SqrtLog.RingProgram.denote
        (SqrtLog.RingProgram.scalarRing 3 t M cache) scalar basis) source) =
        Squarefree.canonical u J jet) :
    rawDenote (SqrtLog.RingProgram.denote
      (SqrtLog.RingProgram.scalarRing 3 t M cache) scalar basis)
      (reindexFactorRaw h (specializeIncidence 3 t M cache
        (cast (congrArg (fun k => Finset (Fin k)) h.symm)
          (Squarefree.decodeMask n mask)) source)) =
      FactorTableDenotation.specializedJet u J mask jet := by
  cases h
  change rawDenote _ source = Squarefree.canonical u J jet at hs
  change rawDenote _ (Normalize.run 3 t M cache
    (HeadEvaluation.specializeEntries (Squarefree.decodeMask m mask) source) []) = _
  rw [FactorTableDenotation.normalized_specialization_raw, hs]
  have hh := QueryJetSemantics.jetScalar_eval_canonical (W := Fin m) u J
    (fun v => decide (v ∈ Squarefree.decodeMask m mask)) jet
  have hf : Squarefree.boolValue (R := R)
      (fun v => decide (v ∈ Squarefree.decodeMask m mask)) =
      (fun v => if v ∈ Squarefree.decodeMask m mask then (1 : R) else 0) := by
    funext v
    simp [Squarefree.boolValue]
  simpa only [FactorTableDenotation.specializedJet, hf] using hh

/-- State coordinates here are the original assignment, high-mask and
    high-value words. These hypotheses identify the supplied Boolean
    assignment with the source state; they are not a numerical oracle. -/
theorem sourceIncidenceRun_raw {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H : Finset (Fin n)) (x : Fin n → Bool) (f : ℕ) (j : Fin n)
    (s : Fin 768 → List Bool) (mask : List Bool)
    (hmask : (s 702).getD j.val false = decide (j ∈ H))
    (hhigh : (s 703).getD j.val false = x j)
    (hbits : ∀ v : Fin n, (s 145).getD v.val false = x v) :
    rawDenote q.p.ops.decode
      (sourceIncidenceRun q H (Squarefree.decodeMask n mask) x f j) =
      FactorTableDenotation.specializedJet q.u q.J mask
        (Factor.factorJet q.p q.ps q.packing n f j.val q.theta s) := by
  by_cases hj : j ∈ H
  · simp only [sourceIncidenceRun, if_pos hj]
    unfold highIncidenceRun
    rw [FactorTableDenotation.rawDenote_constant]
    have hc : q.p.ops.decode
        (if x j then
          (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache).oneRun.1
        else
          (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache).zeroRun.1)
        = if x j then 1 else 0 := by
      change q.p.ops.decode (if x j then q.p.ops.oneRun.1 else q.p.ops.zeroRun.1) = _
      cases x j <;> simp [q.p.ops.one_correct, q.p.ops.zero_correct]
    rw [hc]
    simp only [Factor.factorJet, Factor.choiceStore, PerturbationAssembly.sourceIncidenceJet,
      show (546 : Fin 768) ≠ 574 by decide, show (575 : Fin 768) ≠ 546 by decide,
      show (574 : Fin 768) ≠ 546 by decide, show (575 : Fin 768) ≠ 574 by decide,
      if_false, if_true, hmask, hj, decide_true, hhigh,
      FactorTableDenotation.specializedJet_atom_origin]
  · let rows := pairedCoefficientRows q.p q.ps q.packing n f j.val x
    let h := pairedCoefficientRows_length q f j.val x
    let source := QueryProducerSpace.emittedSource q.p.t q.p.model q.p.modulus q.p.cache
      q.J (q.p.R+1) q.theta rows
    have hs := pairedCoefficientRows_incidence q f j.val x
    let jet := Moments.incidenceJet
      (PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n f j.val)
      (q.p.ops.decode q.theta)
      (∑ v : Fin n,
        (PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n f j.val v).eval
          (q.p.ops.decode q.theta) * (if x v then 1 else 0))
    have he : PerturbationAssembly.castJet h (rawDenote q.p.ops.decode source) =
        Squarefree.canonical q.u q.J jet := hs
    have hr := specializeIncidence_transport_raw q.p.t q.p.modulus q.p.cache
      (LiftRing.of (q.p.model.F q.p.t)) (RingBasis.basis (q.p.model.F q.p.t))
      q.u q.J mask h source jet he
    have hv : Factor.factorJet q.p q.ps q.packing n f j.val q.theta s = jet := by
      simp only [Factor.factorJet, Factor.choiceStore, PerturbationAssembly.sourceIncidenceJet,
        show (574 : Fin 768) ≠ 546 by decide, if_false, if_true, hmask, hj,
        decide_false, Bool.false_eq_true]
      simp only [jet, hbits]
    rw [hv]
    change rawDenote q.p.ops.decode
      (reindexFactorRaw h (specializeIncidence 3 q.p.t q.p.modulus q.p.cache
        (cast (congrArg (fun k => Finset (Fin k)) h.symm)
          (Squarefree.decodeMask n mask)) source)) =
      FactorTableDenotation.specializedJet q.u q.J mask jet at hr
    simp only [sourceIncidenceRun, if_neg hj, lowIncidenceRun]
    exact hr

#print axioms specializeIncidence_transport_raw
#print axioms sourceIncidenceRun_raw

end SpecializedSourceCorrespondence


section SelectedSourceCorrespondence

open SqrtLog SqrtLog.LeafProgram HashCircuitProgram HashCircuitProgram.Native
open MomentsProgram TruncatedRingProgram

/-- A canonical identity dictionary is produced by the original ring unit. -/
theorem sourceOne_raw {r Q n d : ℕ} (q : Factor.Spec r Q n d) :
    rawDenote (n := n) q.p.ops.decode
      (highIncidenceRun q.u q.J q.p.ops.oneRun.1) =
      Squarefree.canonical q.u q.J 1 := by
  unfold highIncidenceRun
  rw [FactorTableDenotation.rawDenote_constant, q.p.ops.one_correct,
    Squarefree.Sparse.atom_origin_one]

/-- The selected factor is the original hash, marked-clause or neutral
    factor, not merely a well-formed truncated dictionary. -/
theorem sourceFactorRun_correct {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H : Finset (Fin n)) (x : Fin n → Bool) (s : Fin 768 → List Bool)
    (mask : List Bool)
    (hmask : ∀ v : Fin n, (s 702).getD v.val false = decide (v ∈ H))
    (hhigh : ∀ v : Fin n, (s 703).getD v.val false = x v)
    (hbits : ∀ v : Fin n, (s 145).getD v.val false = x v)
    (f : ℕ) :
    rawValue q.u q.J q.p.ops.decode
      (factorRun (sourceContextRun q) q.minus
        (highIncidenceRun q.u q.J q.p.ops.oneRun.1)
        (sourceIncidenceRun q H (Squarefree.decodeMask n mask) x f)
        (sourceFactorKind q f)) =
      QueryEvaluation.specializeDense q.u q.J
        (fun v => decide (v ∈ Squarefree.decodeMask n mask)) (q.value s f) := by
  let one := highIncidenceRun (n := n) q.u q.J q.p.ops.oneRun.1
  let inc := sourceIncidenceRun q H (Squarefree.decodeMask n mask) x f
  have hg : TruncatedRingProgram.Good ∅ q.u q.J one := highIncidenceRun_good _ _ _
  have hng : NativeSemantics.Good ∅ q.u q.J one := ⟨hg.valid, hg.nodup⟩
  have ho : NativeSemantics.rawDenote q.p.ops.decode one =
      Squarefree.canonical q.u q.J 1 := sourceOne_raw q
  have hov : rawValue q.u q.J q.p.ops.decode one = 1 :=
    rawValue_constant_one _ _ _ _ q.p.ops.one_correct
  have hi : ∀ v, TruncatedRingProgram.Good ∅ q.u q.J (inc v) :=
    sourceIncidenceRun_good q H (Squarefree.decodeMask n mask) x f
  have hj (v : Fin n) : rawDenote q.p.ops.decode (inc v) =
      FactorTableDenotation.specializedJet q.u q.J mask
        (Factor.factorJet q.p q.ps q.packing n f v.val q.theta s) :=
    sourceIncidenceRun_raw q H x f v s mask (hmask v) (hhigh v) hbits
  have hmul (a : FactorRaw 3 q.p.t n d) :
      rawValue q.u q.J q.p.ops.decode
        (Product.run 3 q.p.t q.ctx.modulus q.ctx.cache q.ctx.table q.u q.J one a []) =
        rawValue q.u q.J q.p.ops.decode a := by
    have he := TruncatedRingProgram.product_dense 3 q.p.t q.ctx.modulus q.ctx.cache
      (LiftRing.of (q.p.model.F q.p.t)) (RingBasis.basis (q.p.model.F q.p.t))
      q.ctx.table (Factor.Semantics.context_table_correct q.p q.u q.J q.width q.widthLength)
      q.u q.J one a
    change rawValue q.u q.J q.p.ops.decode
      (Product.run 3 q.p.t q.ctx.modulus q.ctx.cache q.ctx.table q.u q.J one a []) =
      rawValue q.u q.J q.p.ops.decode one * rawValue q.u q.J q.p.ops.decode a at he
    rw [he, hov, one_mul]
  rw [sourceContextRun_eq]
  by_cases hf : f < q.rows.length
  · have he := FactorAssignmentCallback.hash_step_value (q := q) (one := one)
      (seed := one) (f := f) s mask inc hng hng ho hi hj hf
    dsimp only at he
    rw [hmul, hov, one_mul] at he
    simpa only [sourceFactorKind, dif_pos hf, factorRun] using he
  · by_cases hm : (q.marked && decide (f = q.rows.length)) = true
    · have hmark : q.marked = true ∧ f = q.rows.length := by
        simpa using hm
      have he := FactorAssignmentCallback.marked_step_value (q := q) (one := one)
        (seed := one) (f := f) s mask inc hng hng ho hi hj hmark.1 hmark.2
      dsimp only at he
      rw [hmul, hov, one_mul] at he
      simpa only [sourceFactorKind, dif_neg hf, if_pos hm, factorRun] using he
    · simp only [sourceFactorKind, dif_neg hf, if_neg hm, factorRun,
        Factor.Spec.value, map_one]
      exact hov

/-- Complete selected-factor product correspondence, conditional only on
    matching assignment and mask words, not on supplied numerical values. -/
theorem sourceProductRun_correct {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H : Finset (Fin n)) (x : Fin n → Bool) (s : Fin 768 → List Bool)
    (mask : List Bool)
    (hmask : ∀ v : Fin n, (s 702).getD v.val false = decide (v ∈ H))
    (hhigh : ∀ v : Fin n, (s 703).getD v.val false = x v)
    (hbits : ∀ v : Fin n, (s 145).getD v.val false = x v)
    (ids : List ℕ) :
    rawValue q.u q.J q.p.ops.decode
      (sourceProductRun q H (Squarefree.decodeMask n mask) x ids) =
      QueryEvaluation.specializeDense q.u q.J
        (fun v => decide (v ∈ Squarefree.decodeMask n mask))
        (Squarefree.canonical q.u q.J ((ids.map (q.value s)).prod)) := by
  let one := highIncidenceRun (n := n) q.u q.J q.p.ops.oneRun.1
  have hone : rawValue q.u q.J q.p.ops.decode one = 1 :=
    rawValue_constant_one _ _ _ _ q.p.ops.one_correct
  have hp := factorProductRun_correct (sourceContextRun q)
    (LiftRing.of (q.p.model.F q.p.t)) (RingBasis.basis (q.p.model.F q.p.t))
    (show ∀ i j, RingBasis.basis (q.p.model.F q.p.t) i *
        RingBasis.basis (q.p.model.F q.p.t) j =
      ∑ k, (LiftRing.of (q.p.model.F q.p.t))
        (wordValue 3 q.p.t ((sourceContextRun q).table i j k)) *
        RingBasis.basis (q.p.model.F q.p.t) k from
      Factor.Semantics.context_table_correct q.p q.u q.J q.width q.widthLength)
    q.minus one (sourceIncidenceRun q H (Squarefree.decodeMask n mask) x)
    (sourceFactorKind q) hone ids
  change rawValue q.u q.J q.p.ops.decode
      (sourceProductRun q H (Squarefree.decodeMask n mask) x ids) =
    (ids.map fun id => rawValue q.u q.J q.p.ops.decode
      (factorRun (sourceContextRun q) q.minus one
        (sourceIncidenceRun q H (Squarefree.decodeMask n mask) x id)
        (sourceFactorKind q id))).prod at hp
  rw [hp]
  simp_rw [show ∀ id, rawValue q.u q.J q.p.ops.decode
      (factorRun (sourceContextRun q) q.minus one
        (sourceIncidenceRun q H (Squarefree.decodeMask n mask) x id)
        (sourceFactorKind q id)) =
      QueryEvaluation.specializeDense q.u q.J
        (fun v => decide (v ∈ Squarefree.decodeMask n mask)) (q.value s id) from
    sourceFactorRun_correct q H x s mask hmask hhigh hbits]
  exact FactorAssignmentCorrect.specialized_product (q := q) s _ ids

#print axioms sourceOne_raw
#print axioms sourceFactorRun_correct
#print axioms sourceProductRun_correct

end SelectedSourceCorrespondence


section ResidualSourceCorrespondence

open SqrtLog LeafProgram LeafProgram.NodeSemantics
open MomentsProgram TruncatedRingProgram

/-- Connect the actual ambient dictionary to the original free-variable
    head product. High-coordinate source columns must vanish; the source
    packing construction must establish this premise, not assume it at
    the final countSAT boundary. -/
theorem sourceProductRun_residual {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H : Finset (Fin n)) (high : H → Bool)
    (x : Fin n → Bool) (s : Fin 768 → List Bool) (mask : List Bool)
    (hmask : ∀ v : Fin n, (s 702).getD v.val false = decide (v ∈ H))
    (hhigh : ∀ v : Fin n, (s 703).getD v.val false = x v)
    (hfixed : ∀ v : H, x v.val = high v)
    (hbits : ∀ v : Fin n, (s 145).getD v.val false = x v)
    (hzero : ∀ id j (v : Fin n), v ∈ H →
      PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n id j v = 0)
    (ids : List ℕ) :
    rawValue q.u q.J q.p.ops.decode
      (sourceProductRun q H (Squarefree.decodeMask n mask) x ids) =
      QueryEvaluation.specializeDense q.u q.J
        (fun v : ResidualEmbedding.Free H => decide (v.val ∈ Squarefree.decodeMask n mask))
        (HeadSourceLocality.sourceProduct q H high s ids) := by
  rw [sourceProductRun_correct q H x s mask hmask hhigh hbits]
  exact QueryJetSemantics.actualProduct_specializeDense q H high s hmask
    (fun v => (hhigh v.val).trans (hfixed v)) hzero ids
    (fun v => decide (v ∈ Squarefree.decodeMask n mask))
    (fun v => decide (v.val ∈ Squarefree.decodeMask n mask)) (fun _ => rfl)

#print axioms sourceProductRun_residual

end ResidualSourceCorrespondence


section HeadFiberCorrespondence

open SqrtLog LeafProgram LeafProgram.NodeSemantics
open MomentsProgram TruncatedRingProgram

/-- The original addressed incidence producer excludes every high owner.
    Owner-fiber summation therefore produces exactly zero in those columns,
    even when the incidence list contains duplicate records. -/
theorem addressedSource_high_zero {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H : Finset (Fin n)) (scopes : List (List ℕ)) (highMask : List Bool)
    (hlen : highMask.length = n)
    (hps : q.ps = PackingIncidenceInput.addressedEntries scopes n highMask)
    (hm : ∀ v : Fin n, v ∈ H →
      highMask.get (Fin.cast hlen.symm v) = true)
    (id j : ℕ) (v : Fin n) (hv : v ∈ H) :
    PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n id j v = 0 := by
  apply LeafProgram.NodeConcrete.fixedSourceRow_zero
  intro a ha he
  rw [hps, PackingIncidenceInput.addressedEntries] at ha
  obtain ⟨p, hp, hpa⟩ := List.mem_map.mp ha
  have howner : p.1 = v.val := (congrArg Prod.fst hpa).trans he
  have hbad := LeafStatisticsSemantics.native_no_high_owner scopes highMask
    (Fin.cast hlen.symm v) (hm v hv) p.2
  apply hbad
  change (v.val, p.2) ∈ PackingIncidenceInput.Semantics.nativeEntries scopes highMask
  rw [← howner]
  simpa only [Prod.mk.eta] using hp

/-- Identify the exact original fiber, including the correction-support
    gate. The enumeration equivalence, source words and gate alignment
    must be supplied by the concrete head loader; none contains a score. -/
theorem sourceHeadRun_fiberValue {r Q n d h rows : ℕ}
    (q : Factor.Spec r Q n d) (node : Fin Q) (H E U : Finset (Fin n))
    (high : H → Bool) (owner : Fin q.ps.length → Fin n)
    (head : Fin Q → Fin n → Fin r) (g : Fin r)
    (reps : ∀ k, Moments.Head (fun v : ResidualEmbedding.Free H => head node v.val) k → Bool)
    (A : Fin rows → Fin h → ℤ) (rep : Fin (2^h)) (support : Finset (Fin h))
    (enumerate : Fin (2^h) ≃
      (Moments.Head (fun v : ResidualEmbedding.Free H => head node v.val) g → Bool))
    (assignment : Fin (2^h) → Fin n → Bool) (state : Fin (2^h) → Fin 768 → List Bool)
    (mask : List Bool) (hU : Squarefree.decodeMask n mask = U)
    (hgate : ∀ i, restrictedGate A rep support i = true ↔
      HeadSourceLocality.freeLabel q.p q.ps q.packing owner head H node g (enumerate i) =
        HeadSourceLocality.freeLabel q.p q.ps q.packing owner head H node g (reps g) ∧
      (∀ v, v.val.val ∈ E → enumerate i v = true))
    (hmask : ∀ i (v : Fin n), (state i 702).getD v.val false = decide (v ∈ H))
    (hhigh : ∀ i (v : Fin n), (state i 703).getD v.val false = assignment i v)
    (hfixed : ∀ i (v : H), assignment i v.val = high v)
    (hbits : ∀ i (v : Fin n), (state i 145).getD v.val false = assignment i v)
    (h145 : ∀ i, state i 145 = HeadSourceLocality.stateFor H high
      (Moments.assemble (fun v : ResidualEmbedding.Free H => head node v.val)
        (Function.update reps g (enumerate i))) 145)
    (hzero : ∀ id j (v : Fin n), v ∈ H →
      PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n id j v = 0)
    (ids : List ℕ) :
    rawValue q.u q.J q.p.ops.decode
      (sourceHeadRun q H U A rep support assignment ids) =
      QueryVisitorHead.fiberValue q q.u node H E U high owner head g reps ids := by
  rw [sourceHeadRun_correct]
  unfold QueryVisitorHead.fiberValue
  apply Fintype.sum_equiv enumerate
  intro i
  by_cases hg : restrictedGate A rep support i = true
  · simp only [if_pos hg, if_pos ((hgate i).mp hg)]
    have hp := sourceProductRun_residual q H high (assignment i) (state i) mask
      (hmask i) (hhigh i) (hfixed i) (hbits i) hzero ids
    rw [hU] at hp
    rw [hp, HeadSourceLocality.sourceProduct_assignment_word q H high
      (state i) _ (h145 i) ids]
  · have hno := fun h => hg ((hgate i).mpr h)
    simp only [if_neg hg, if_neg hno]

#print axioms addressedSource_high_zero
#print axioms sourceHeadRun_fiberValue

end HeadFiberCorrespondence


section PhysicalHeadAlignment

open SqrtLog LayoutProgram LeafProgram
open BucketTupleProgram.Concrete

/-- The support gate reads the same selected physical coordinates as
    the original head loader. This retains their actual order. -/
def orderedSupport {n : ℕ} (js : List ℕ) (hb : ∀ v ∈ js, v < n)
    (E : Finset (Fin n)) : Finset (Fin js.length) :=
  Finset.univ.filter fun i => (⟨js.get i, hb _ (List.get_mem js i)⟩ : Fin n) ∈ E

/-- The typed equivalence is proof-side only; the executable scan uses
    the original finite rank and selected physical ID list. -/
noncomputable def orderedHeadEnumeration {n r : ℕ} (H : Finset (Fin n))
    (head : ResidualEmbedding.Free H → Fin r) (g : Fin r)
    (js : List ℕ) (hb : ∀ v ∈ js, v < n) (hn : js.Nodup)
    (hs : ∀ v : Fin n, v.val ∈ js ↔ ∃ hv : v ∉ H, head ⟨v, hv⟩ = g) :
    Fin (2^js.length) ≃ (Moments.Head head g → Bool) :=
  (AttainedSignatures.assignmentEquiv js.length).trans
    (freeAssignmentEquiv H head g js hb hn hs).symm

/-- Both support acceptance and full integer signature equality are the
    original source-head gate. The matrix premise identifies the actual
    unshifted physical rows; no numerical leaf value is supplied. -/
theorem orderedHeadGate {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H E : Finset (Fin n)) (node : Fin Q) (head : Fin Q → Fin n → Fin r)
    (owner : Fin q.ps.length → Fin n) (g : Fin r)
    (js : List ℕ) (hb : ∀ v ∈ js, v < n) (hn : js.Nodup)
    (hs : ∀ v : Fin n, v.val ∈ js ↔ ∃ _ : v ∉ H, head node v = g)
    (A : Fin q.ps.length → Fin js.length → ℤ)
    (hA : ∀ j i, A j i = LayoutProducedMatrix.literalNat q.packing owner
      q.p.aWord.length q.p.R node j.val (js.get i))
    (rep i : Fin (2^js.length)) :
    let enum := orderedHeadEnumeration H
      (fun v : ResidualEmbedding.Free H => head node v.val) g js hb hn hs
    restrictedGate A rep (orderedSupport js hb E) i = true ↔
      HeadSourceLocality.freeLabel q.p q.ps q.packing owner head H node g (enum i) =
        HeadSourceLocality.freeLabel q.p q.ps q.packing owner head H node g (enum rep) ∧
      (∀ v, v.val.val ∈ E → enum i v = true) := by
  let h := fun v : ResidualEmbedding.Free H => head node v.val
  let e := freeAssignmentEquiv H h g js hb hn hs
  let order := freeOrder H h g js hb hn hs
  let enum := orderedHeadEnumeration H h g js hb hn hs
  change restrictedGate A rep (orderedSupport js hb E) i = true ↔ _
  have henum (k : Fin (2^js.length)) :
      e (enum k) = AttainedSignatures.assignmentEquiv js.length k := by
    change e (e.symm (AttainedSignatures.assignmentEquiv js.length k)) = _
    exact Equiv.apply_symm_apply e _
  have hkey (k : Fin (2^js.length)) :
      AttainedSignatures.integerKey A k =
        HeadSourceLocality.freeLabel q.p q.ps q.packing owner head H node g (enum k) := by
    have he := SignatureKeySource.ordered_signature q.p q.ps q.packing owner head H
      node g js hb hn hs (enum k)
    change LayoutSignatureBound.boolSignature _
      (e (enum k)) = _ at he
    rw [henum] at he
    unfold AttainedSignatures.integerKey
    have hm : A = fun j i => LayoutProducedMatrix.literalNat q.packing owner
        q.p.aWord.length q.p.R node j.val (js.get i) := by
      funext j i
      exact hA j i
    rw [hm]
    exact he
  have hbit (j : Fin js.length) :
      AttainedSignatures.assignmentEquiv js.length i j = enum i (order j) :=
    (congrFun (henum i) j).symm
  have hcoord (j : Fin js.length) :
      (order j).val.val = (⟨js.get j, hb _ (List.get_mem js j)⟩ : Fin n) := by
    exact freeOrderFun_val H h g js hb hs j
  have hsupport (j : Fin js.length) :
      j ∈ orderedSupport js hb E ↔ (order j).val.val ∈ E := by
    simp only [orderedSupport, Finset.mem_filter, Finset.mem_univ, true_and, hcoord]
  rw [restrictedGate_true, hkey, hkey]
  apply and_congr_right
  intro _
  constructor
  · intro ha v hv
    let j := order.symm v
    have hj : order j = v := Equiv.apply_symm_apply order v
    have hm : j ∈ orderedSupport js hb E := (hsupport j).mpr (by rw [hj]; exact hv)
    have hb' := ha j hm
    rw [hbit, hj] at hb'
    exact hb'
  · intro ha j hj
    rw [hbit]
    exact ha (order j) ((hsupport j).mp hj)

#print axioms orderedHeadGate

end PhysicalHeadAlignment


section ExecutableHeadAssembly

open SqrtLog LeafProgram
open BucketTupleProgram.Concrete
open MomentsProgram TruncatedRingProgram

/-- Read one bit in the actual selected-ID order. Absent IDs return false;
    the correspondence theorem below uses only IDs present in the head. -/
def orderedHeadBitRun (js : List ℕ) (rank : Fin (2^js.length)) (v : ℕ) : Bool :=
  if h : js.idxOf v < js.length then
    AttainedSignatures.assignmentEquiv js.length rank ⟨js.idxOf v, h⟩
  else false

theorem orderedHeadBitRun_correct {n r : ℕ} (H : Finset (Fin n))
    (head : ResidualEmbedding.Free H → Fin r) (g : Fin r)
    (js : List ℕ) (hb : ∀ v ∈ js, v < n) (hn : js.Nodup)
    (hs : ∀ v : Fin n, v.val ∈ js ↔ ∃ hv : v ∉ H, head ⟨v, hv⟩ = g)
    (rank : Fin (2^js.length)) (v : Moments.Head head g) :
    orderedHeadBitRun js rank v.val.val.val =
      orderedHeadEnumeration H head g js hb hn hs rank v := by
  let order := freeOrder H head g js hb hn hs
  let j := order.symm v
  have hj : order j = v := Equiv.apply_symm_apply order v
  have hc : (order j).val.val = idOrder js hb j := freeOrderFun_val H head g js hb hs j
  have hv : js.get j = v.val.val.val := by
    rw [hj] at hc
    exact (congrArg Fin.val hc).symm
  have hi : js.idxOf v.val.val.val = j.val := by
    rw [← hv]
    simpa only [List.get_eq_getElem] using hn.idxOf_getElem j.val j.isLt
  have hb' : js.idxOf v.val.val.val < js.length := hi ▸ j.isLt
  unfold orderedHeadBitRun
  rw [dif_pos hb']
  change AttainedSignatures.assignmentEquiv js.length rank _ =
    AttainedSignatures.assignmentEquiv js.length rank j
  exact congrArg (AttainedSignatures.assignmentEquiv js.length rank) (Fin.ext hi)

/-- Assemble all physical head ranks, with the fixed high assignment.
    No proof-side inverse equivalence or choice is executed. -/
def orderedAmbientRun {n r : ℕ} (H : Finset (Fin n)) (high : H → Bool)
    (head : Fin n → Fin r) (js : Fin r → List ℕ)
    (rank : (g : Fin r) → Fin (2^(js g).length)) (v : Fin n) : Bool :=
  if hv : v ∈ H then high ⟨v,hv⟩
  else orderedHeadBitRun (js (head v)) (rank (head v)) v.val

theorem orderedAmbientRun_correct {n r : ℕ} (H : Finset (Fin n)) (high : H → Bool)
    (head : Fin n → Fin r) (js : Fin r → List ℕ)
    (hb : ∀ g v, v ∈ js g → v < n) (hn : ∀ g, (js g).Nodup)
    (hs : ∀ g (v : Fin n), v.val ∈ js g ↔ ∃ _ : v ∉ H, head v = g)
    (rank : (g : Fin r) → Fin (2^(js g).length)) :
    orderedAmbientRun H high head js rank =
      HighIncidence.glue H high
        (Moments.assemble (fun v : ResidualEmbedding.Free H => head v.val)
          (fun g => orderedHeadEnumeration H _ g (js g) (hb g) (hn g) (hs g) (rank g))) := by
  funext v
  by_cases hv : v ∈ H
  · simp [orderedAmbientRun, HighIncidence.glue, hv]
  · simp only [orderedAmbientRun, HighIncidence.glue, dif_neg hv, Moments.assemble]
    exact orderedHeadBitRun_correct H _ (head v) (js (head v))
      (hb (head v)) (hn (head v)) (hs (head v)) (rank (head v)) ⟨⟨v,hv⟩,rfl⟩

/-- The three relevant source words are built from the same assignment.
    This is not a simulation of every physical stack. -/
def assignmentStateRun {n : ℕ} (H : Finset (Fin n)) (x : Fin n → Bool) :
    Fin 768 → List Bool :=
  fun i => if i = 702 then List.ofFn (fun v : Fin n => decide (v ∈ H))
    else if i = 145 ∨ i = 703 then List.ofFn x else []

theorem assignmentStateRun_mask {n : ℕ} (H : Finset (Fin n))
    (x : Fin n → Bool) (v : Fin n) :
    (assignmentStateRun H x 702).getD v.val false = decide (v ∈ H) := by
  simp [assignmentStateRun, List.getD_eq_getElem?_getD, v.isLt]

theorem assignmentStateRun_high {n : ℕ} (H : Finset (Fin n))
    (x : Fin n → Bool) (v : Fin n) :
    (assignmentStateRun H x 703).getD v.val false = x v := by
  simp [assignmentStateRun, List.getD_eq_getElem?_getD, v.isLt]

theorem assignmentStateRun_bits {n : ℕ} (H : Finset (Fin n))
    (x : Fin n → Bool) (v : Fin n) :
    (assignmentStateRun H x 145).getD v.val false = x v := by
  simp [assignmentStateRun, List.getD_eq_getElem?_getD, v.isLt]

theorem assignmentStateRun_word {n : ℕ} (H : Finset (Fin n))
    (high : H → Bool) (x : ResidualEmbedding.Free H → Bool) :
    assignmentStateRun H (HighIncidence.glue H high x) 145 =
      HeadSourceLocality.stateFor H high x 145 := by
  simp [assignmentStateRun, HeadSourceLocality.stateFor]

/-- A complete candidate assignment changes only the current head rank;
    the other heads retain their emitted representatives. -/
def orderedCandidateRun {n r : ℕ} (H : Finset (Fin n)) (high : H → Bool)
    (head : Fin n → Fin r) (js : Fin r → List ℕ)
    (rep : (g : Fin r) → Fin (2^(js g).length))
    (g : Fin r) (rank : Fin (2^(js g).length)) : Fin n → Bool :=
  orderedAmbientRun H high head js (Function.update rep g rank)

theorem orderedCandidateRun_correct {n r : ℕ} (H : Finset (Fin n)) (high : H → Bool)
    (head : Fin n → Fin r) (js : Fin r → List ℕ)
    (hb : ∀ g v, v ∈ js g → v < n) (hn : ∀ g, (js g).Nodup)
    (hs : ∀ g (v : Fin n), v.val ∈ js g ↔ ∃ _ : v ∉ H, head v = g)
    (rep : (g : Fin r) → Fin (2^(js g).length)) (g : Fin r)
    (rank : Fin (2^(js g).length)) :
    orderedCandidateRun H high head js rep g rank =
      HighIncidence.glue H high
        (Moments.assemble (fun v : ResidualEmbedding.Free H => head v.val)
          (Function.update
            (fun k => orderedHeadEnumeration H _ k (js k) (hb k) (hn k) (hs k) (rep k))
            g (orderedHeadEnumeration H _ g (js g) (hb g) (hn g) (hs g) rank))) := by
  unfold orderedCandidateRun
  rw [orderedAmbientRun_correct H high head js hb hn hs]
  congr 2
  funext k
  by_cases hk : k = g
  · subst k
    simp
  · simp [Function.update_of_ne hk]

#print axioms orderedHeadBitRun_correct
#print axioms orderedAmbientRun_correct
#print axioms assignmentStateRun_word
#print axioms orderedCandidateRun_correct

end ExecutableHeadAssembly


section IntegratedHeadLeaf

open SqrtLog LayoutProgram LeafProgram
open MomentsProgram TruncatedRingProgram

/-- Evaluate a head from its physical rank tuple and selected-coordinate
    lists, rather than an externally supplied assignment callback. -/
def orderedHeadRun {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H E U : Finset (Fin n)) (high : H → Bool) (head : Fin n → Fin r)
    (js : Fin r → List ℕ) (hb : ∀ g v, v ∈ js g → v < n)
    (A : (g : Fin r) → Fin q.ps.length → Fin (js g).length → ℤ)
    (rep : (g : Fin r) → Fin (2^(js g).length))
    (g : Fin r) (ids : List ℕ) :=
  sourceHeadRun q H U (A g) (rep g) (orderedSupport (js g) (hb g) E)
    (orderedCandidateRun H high head js rep g) ids

/-- All assignment-state and support alignment hypotheses of the original
    fiber theorem are discharged by the executable ordered reconstruction. -/
theorem orderedHeadRun_correct {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (node : Fin Q) (H E U : Finset (Fin n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin n) (head : Fin Q → Fin n → Fin r)
    (js : Fin r → List ℕ) (hb : ∀ g v, v ∈ js g → v < n)
    (hn : ∀ g, (js g).Nodup)
    (hs : ∀ g (v : Fin n), v.val ∈ js g ↔ ∃ _ : v ∉ H, head node v = g)
    (A : (g : Fin r) → Fin q.ps.length → Fin (js g).length → ℤ)
    (hA : ∀ g j i, A g j i = LayoutProducedMatrix.literalNat q.packing owner
      q.p.aWord.length q.p.R node j.val ((js g).get i))
    (rep : (g : Fin r) → Fin (2^(js g).length))
    (g : Fin r) (ids : List ℕ)
    (hzero : ∀ id j (v : Fin n), v ∈ H →
      PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n id j v = 0) :
    rawValue q.u q.J q.p.ops.decode
      (orderedHeadRun q H E U high (head node) js hb A rep g ids) =
      QueryVisitorHead.fiberValue q q.u node H E U high owner head g
        (fun k => orderedHeadEnumeration H _ k (js k) (hb k) (hn k) (hs k) (rep k))
        ids := by
  let enum := fun k => orderedHeadEnumeration H
    (fun v : ResidualEmbedding.Free H => head node v.val) k
    (js k) (hb k) (hn k) (hs k)
  let x := orderedCandidateRun H high (head node) js rep g
  unfold orderedHeadRun
  apply sourceHeadRun_fiberValue q node H E U high owner head g
    (fun k => enum k (rep k)) (A g) (rep g) (orderedSupport (js g) (hb g) E)
    (enum g) x (fun i => assignmentStateRun H (x i)) (Squarefree.encodeMask U)
  · exact Squarefree.decodeMask_encodeMask U
  · intro i
    exact orderedHeadGate q H E node head owner g (js g) (hb g) (hn g)
      (hs g) (A g) (hA g) (rep g) i
  · intro i v
    exact assignmentStateRun_mask H (x i) v
  · intro i v
    exact assignmentStateRun_high H (x i) v
  · intro i v
    change orderedCandidateRun H high (head node) js rep g i v.val = high v
    simp [orderedCandidateRun, orderedAmbientRun, v.property]
  · intro i v
    exact assignmentStateRun_bits H (x i) v
  · intro i
    change assignmentStateRun H (orderedCandidateRun H high (head node) js rep g i) 145 = _
    rw [orderedCandidateRun_correct H high (head node) js hb hn hs]
    exact assignmentStateRun_word H high _
  · exact hzero

/-- Numerical emitted leaf: compute every head, multiply the normalized
    dictionaries, and only then perform the original marker readout. -/
def orderedLeafRun {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (H E U : Finset (Fin n)) (high : H → Bool) (head : Fin n → Fin r)
    (js : Fin r → List ℕ) (hb : ∀ g v, v ∈ js g → v < n)
    (A : (g : Fin r) → Fin q.ps.length → Fin (js g).length → ℤ)
    (rep : (g : Fin r) → Fin (2^(js g).length)) (ids : Fin r → List ℕ) :=
  dictionaryLeafRun (t := q.u) (J := q.J)
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache)
    (fun g => orderedHeadRun q H E U high head js hb A rep g (ids g))

theorem orderedLeafRun_correct {r Q n d : ℕ} (q : Factor.Spec r Q n d)
    (node : Fin Q) (H E U : Finset (Fin n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin n) (head : Fin Q → Fin n → Fin r)
    (js : Fin r → List ℕ) (hb : ∀ g v, v ∈ js g → v < n)
    (hn : ∀ g, (js g).Nodup)
    (hs : ∀ g (v : Fin n), v.val ∈ js g ↔ ∃ _ : v ∉ H, head node v = g)
    (A : (g : Fin r) → Fin q.ps.length → Fin (js g).length → ℤ)
    (hA : ∀ g j i, A g j i = LayoutProducedMatrix.literalNat q.packing owner
      q.p.aWord.length q.p.R node j.val ((js g).get i))
    (rep : (g : Fin r) → Fin (2^(js g).length)) (ids : Fin r → List ℕ)
    (hzero : ∀ id j (v : Fin n), v ∈ H →
      PerturbationAssembly.fixedSourceRow q.p q.ps q.packing n id j v = 0) :
    decodeArray q.p.ops.decode
      (orderedLeafRun q H E U high (head node) js hb A rep ids).1 =
      Dense.readout (∏ g : Fin r,
        QueryVisitorHead.fiberValue q q.u node H E U high owner head g
          (fun k => orderedHeadEnumeration H _ k (js k) (hb k) (hn k) (hs k) (rep k))
          (ids g)) := by
  unfold orderedLeafRun
  calc
    _ = Dense.readout (∏ g : Fin r, rawValue q.u q.J q.p.ops.decode
        (orderedHeadRun q H E U high (head node) js hb A rep g (ids g))) :=
      dictionaryLeafRun_correct q.p.ops _
        (fun g => (sourceHeadRun_good q H U (A g) (rep g)
          (orderedSupport (js g) (hb g) E)
          (orderedCandidateRun H high (head node) js rep g) (ids g)).nodup)
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro g _
      exact orderedHeadRun_correct q node H E U high owner head js hb hn hs A hA rep g
        (ids g) hzero

#print axioms orderedHeadRun_correct
#print axioms orderedLeafRun_correct

end IntegratedHeadLeaf


section ProducedLeaf

open SqrtLog LeafProgram
open SignatureTupleSource SignatureTupleDFS SignatureTupleTraversal
open MomentsProgram TruncatedRingProgram

/-- The numerical leaf uses the original selected columns, matrix and
    factor IDs. It consumes ranks rather than proof-side representatives. -/
def producedLeafRun (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H E U : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (rep : (g : Fin s.input.r) → Fin (2^s.headSize g.val)) :=
  orderedLeafRun q H E U high (head s.input.node)
    (fun g => LeafHeadSetupProgram.selectedHeads s.input.n s.input.rows s.input.low
      (s.base + g.val))
    (fun _ => HeadIdentifierProgram.chosenIds_bound _ _)
    (fun g j i => SignatureTupleLoader.integerMatrix s.input s.owner
      (s.base + g.val) (Fin.cast facts.dimension j) i)
    rep (QueryVisitorHead.factorIds s.input)

/-- The numerical leaf agrees with the original attained-signature emission.
    The source certificate contains no precomputed numerical score. -/
theorem producedLeafRun_correct (s : ProducedSource) {d : ℕ}
    (q : Factor.Spec s.input.r s.input.Q s.input.n d)
    (H E U : Finset (Fin s.input.n)) (high : H → Bool)
    (owner : Fin q.ps.length → Fin s.input.n)
    (head : Fin s.input.Q → Fin s.input.n → Fin s.input.r)
    (facts : QueryVisitorHead.SourceFacts s.input q H owner s.owner head)
    (hu : q.u = q.p.t)
    (ancestors : Prefix (Representatives s.key) s.input.r) :
    decodeArray q.p.ops.decode
      (producedLeafRun s q H E U high owner head facts (fun g => (ancestors g).val)).1 =
      SignatureTupleRun.emittedValue s q H E U high owner head facts ancestors := by
  let js := fun (g : Fin s.input.r) =>
    LeafHeadSetupProgram.selectedHeads s.input.n s.input.rows s.input.low (s.base + g.val)
  have hb : ∀ g v, v ∈ js g → v < s.input.n :=
    fun _ => HeadIdentifierProgram.chosenIds_bound _ _
  have hn : ∀ g, (js g).Nodup :=
    fun _ => HeadIdentifierProgram.chosenIds_nodup _ _
  have hs : ∀ g (v : Fin s.input.n), v.val ∈ js g ↔
      ∃ _ : v ∉ H, head s.input.node v = g := facts.selected
  let A := fun (g : Fin s.input.r) (j : Fin q.ps.length) (i : Fin (js g).length) =>
    SignatureTupleLoader.integerMatrix s.input s.owner (s.base + g.val)
      (Fin.cast facts.dimension j) i
  have hA : ∀ g j i, A g j i = LayoutProducedMatrix.literalNat q.packing owner
      q.p.aWord.length q.p.R s.input.node j.val ((js g).get i) := by
    intro g j i
    unfold A SignatureTupleLoader.integerMatrix
    exact (facts.literal j.val ((js g).get i)).symm
  have he := orderedLeafRun_correct q s.input.node H E U high owner head
    js hb hn hs A hA (fun g => (ancestors g).val)
    (QueryVisitorHead.factorIds s.input) facts.source_zero
  unfold producedLeafRun SignatureTupleRun.emittedValue
  refine he.trans ?_
  change Dense.readout (∏ g : Fin s.input.r,
    QueryVisitorHead.fiberValue q q.u s.input.node H E U high owner head g
      (SignatureTupleRun.emittedRepresentatives s q H owner head facts ancestors)
      (QueryVisitorHead.factorIds s.input g)) =
    Dense.readout (∏ g : Fin s.input.r,
      QueryVisitorHead.fiberValue q q.p.t s.input.node H E U high owner head g
        (SignatureTupleRun.emittedRepresentatives s q H owner head facts ancestors)
        (QueryVisitorHead.factorIds s.input g))
  exact congrArg (fun u => Dense.readout (∏ g : Fin s.input.r,
    QueryVisitorHead.fiberValue q u s.input.node H E U high owner head g
      (SignatureTupleRun.emittedRepresentatives s q H owner head facts ancestors)
      (QueryVisitorHead.factorIds s.input g))) hu

#print axioms producedLeafRun_correct

end ProducedLeaf

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveLeaf
