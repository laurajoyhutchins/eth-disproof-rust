import QueryStreamIntegerCoordinates
import QueryStreamConstructiveLeaf
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LayoutProgramSourceParameters

/-! The source-row evaluator needs encoded numerical data, not the
mathematical denominator unit. Retain that unit in the reference proof
and project the execution fields into a separate data record. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamSourceRuntime

open SqrtLog SubexpLiftRing SubexpQuarticRing
open LayoutProgram IntegerRingLiftProgram
open MulticolorTypes Subexp.ConstructivePacking
open SubexpSymbolicCost SubexpTaylorExecution SubexpRepresentedRows

/-- Use the original canonical coefficient encoding with explicit constant
coordinates. No evaluation of a quotient-coordinate inverse is needed. -/
def integerWordRun (t d : ℕ) (z : ℤ) : ModelCode t d :=
  fun i => encodeWord 3 t (QueryStreamIntegerCoordinates.coordinates t d z i)

theorem integerWordRun_correct (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d)
    (model : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : RingProgram.ScalarCache 3 t) (z : ℤ) :
    (RingProgram.modelRing t ht hd model M cache).decode (integerWordRun t d z) =
      (z : model.O t) := by
  rw [RingProgram.modelRing_decode]
  simp only [integerWordRun, wordValue_encodeWord]
  change (RingBasis.coordinates (model.F t) (model.F_monic t ht)
    (model.F_degree t ht)).symm (QueryStreamIntegerCoordinates.coordinates t d z) = _
  rw [RingBasis.coordinates_symm]
  exact QueryStreamIntegerCoordinates.reconstruct t d hd
    (LiftRing.of (model.F t)) (RingBasis.basis (model.F t))
    (by simp [RingBasis.basis]) z

/-- Equality of the actual canonical words, not just their decoded values. -/
theorem integerWordRun_eq_represent (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d)
    (model : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : RingProgram.ScalarCache 3 t) (z : ℤ) :
    integerWordRun t d z = SourceBank.Parameters.represent t ht model (z : model.O t) := by
  have h := congrArg (model.coordinates t ht)
    (integerWordRun_correct t ht hd model M cache z)
  rw [RingProgram.modelRing_coordinates] at h
  simp only [integerWordRun, wordValue_encodeWord] at h
  funext i
  exact congrArg (encodeWord 3 t) (congrFun h i)

/-- Computational fields actually consumed by the represented source rows.
The mathematical quotient unit, its inverse proof and reference row
polynomial are absent from this data structure. -/
structure Runtime (r Q d : ℕ) where
  t : ℕ
  model : RingModel.Data d
  modulus : SubexpPreparedQuartic.Modulus 3 t
  cache : RingProgram.ScalarCache 3 t
  A : ℕ
  R : ℕ
  minusOne : ModelCode t d
  invDenom : ModelCode t d
  integerWord : ℤ → ModelCode t d

def ofParameters {r Q d : ℕ} (p : SourceBank.Parameters r Q d) : Runtime r Q d :=
  ⟨p.t,p.model,p.modulus,p.cache,p.aWord.length,p.R,p.minusOne,p.invDenom,p.integerWord⟩

/-- Assemble runtime fields using the original supplied polynomial, scalar
cache and inverse word; do not first create a mathematical unit. -/
def ofInputsRun (s : LeafHeadSetupProgram.Native.Inputs)
    (t : ℕ) {d : ℕ} (model : RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t) (cache : RingProgram.ScalarCache 3 t)
    (minusOne inv : ModelCode t d) : Runtime s.r s.Q d :=
  ⟨t,model,M,cache,s.height.length,s.R,minusOne,inv,integerWordRun t d⟩

theorem ofInputsRun_eq (s : LeafHeadSetupProgram.Native.Inputs)
    (words : List (List Bool))
    (hc : LeafHeadSetupProgram.CacheCorrect s.height
      (LeafHeadSetupProgram.unary s.R) s.width words)
    (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d) (model : RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t) (cache : RingProgram.ScalarCache 3 t)
    (hz : BinaryArithmetic.toNat cache.zero.val < 3^t)
    (minusOne inv : ModelCode t d)
    (hm : (RingProgram.modelRing t ht hd model M cache).decode minusOne = -1)
    (hi : (RingProgram.modelRing t ht hd model M cache).decode inv *
      (2 : model.O t)^(s.R-1)=1) (hfield : s.Q < 3^d) :
    ofInputsRun s t model M cache minusOne inv =
      ofParameters (SourceBank.Parameters.ofInputs s words hc t ht hd model M cache
        hz minusOne inv hm hi hfield) := by
  have he : integerWordRun t d =
      fun z => SourceBank.Parameters.represent t ht model (z : model.O t) := by
    funext z
    exact integerWordRun_eq_represent t ht hd model M cache z
  unfold ofInputsRun ofParameters SourceBank.Parameters.ofInputs
  rw [he]

/-- Retain the original denominator producer and scalar cache. The
irreducible polynomial is the one returned by the existing search. -/
def ofProducedRun (s : LeafHeadSetupProgram.Native.Inputs)
    (m : LeafParametersProgram.Circuit.Model) (hd : 0 < m.val 34)
    (M : SubexpPreparedQuartic.Modulus 3 (m.val 33))
    (cache : RingProgram.ScalarCache 3 (m.val 33))
    (half : RingProgram.ScalarCode 3 (m.val 33)) : Runtime s.r s.Q (m.val 34) :=
  ofInputsRun s (m.val 33) (IrreducibleSearch.data hd) M cache
    (LeafProgram.Constants.constantCode (m.val 34) cache.minusOne cache.zero)
    (LayoutDenominatorProgramQuery.value (m.val 33) (IrreducibleSearch.data hd) M cache half s.R)

theorem ofProducedRun_eq (s : LeafHeadSetupProgram.Native.Inputs)
    (words : List (List Bool))
    (hc : LeafHeadSetupProgram.CacheCorrect s.height
      (LeafHeadSetupProgram.unary s.R) s.width words)
    (m : LeafParametersProgram.Circuit.Model) (ht : 0 < m.val 33) (hd : 0 < m.val 34)
    (M : SubexpPreparedQuartic.Modulus 3 (m.val 33))
    (cache : RingProgram.ScalarCache 3 (m.val 33))
    (half : RingProgram.ScalarCode 3 (m.val 33)) (e : LeafRingSetupProgram.Data)
    (hp : LeafRingSetupProgram.Produced m hd M cache half e)
    (hfield : s.Q < 3^(m.val 34)) :
    ofProducedRun s m hd M cache half =
      ofParameters (SourceBank.Parameters.ofProduced s words hc m ht hd M cache half e hp hfield) :=
  by
  unfold ofProducedRun SourceBank.Parameters.ofProduced
  exact ofInputsRun_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The original local row circuit, now supplied only with runtime data. -/
def localRun {r Q d : ℕ} (p : Runtime r Q d) (u y : UniversalType r Q 1) :=
  LayoutProgram.sourceCode (RingProgram.modelProgram p.t p.model p.modulus p.cache)
    (SourceCache.native p.t p.model p.modulus p.cache p.minusOne)
    p.integerWord p.invDenom p.A p.R u 0 y

theorem localRun_eq {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (u y : UniversalType r Q 1) :
    localRun (ofParameters p) u y =
      QueryStreamConstructiveLeaf.localSourceRun p u y := rfl

/-- Preserve the original packed entry branches and source fiber order. -/
def packedRun {r Q d D : ℕ} (p : Runtime r Q d)
    (P : PackingData (Fin D) (UniversalType r Q 1)) (row col : ℕ) :=
  let ops := RingProgram.modelProgram p.t p.model p.modulus p.cache
  if hr : row < D then
    if hc : col < D then
      LayoutProgram.packedCode ops P (localRun p) ⟨row,hr⟩ ⟨col,hc⟩
    else .constant ops.zeroRun.1
  else .constant ops.zeroRun.1

theorem packedRun_eq {r Q d D : ℕ} (p : SourceBank.Parameters r Q d)
    (P : PackingData (Fin D) (UniversalType r Q 1)) (row col : ℕ) :
    packedRun (ofParameters p) P row col =
      QueryStreamConstructiveLeaf.packedSourceRun p P row col := rfl

def rowRun {r Q d : ℕ} (p : Runtime r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :=
  let ops := RingProgram.modelProgram p.t p.model p.modulus p.cache
  if (literal, ambient + factor) ∈ ps then
    sumCode ops.zeroRun.1
      ((LayoutOwnerFiberProgram.fiberIndices owner 0 ps).map
        (packedRun p P (ps.idxOf (literal, ambient + factor))))
  else .constant ops.zeroRun.1

theorem rowRun_eq {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    rowRun (ofParameters p) ps P ambient factor literal owner =
      QueryStreamConstructiveLeaf.sourceRowCodeRun p ps P ambient factor literal owner := rfl

/-- The runtime uses the exact source-row polynomial and therefore inherits
the already qualified reference correctness result. -/
theorem rowRun_correct {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    (mapCode p.ops.decode (rowRun (ofParameters p) ps P ambient factor literal owner)).denote =
      LayoutSourceRowsProgram.sourceRowFamily ps ambient factor literal
        (LayoutSourceRowsProgram.totalPackedSource p P) owner := by
  rw [rowRun_eq]
  exact QueryStreamConstructiveLeaf.sourceRowCodeRun_correct p ps P ambient factor literal owner

/-- Materialize the same R+1 coefficient words as the verified evaluator. -/
def coefficientRun {r Q d : ℕ} (p : Runtime r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    List (DensePolynomialProgram.Coeff (baseWidth 3 p.t) d) :=
  let ops := RingProgram.modelProgram p.t p.model p.modulus p.cache
  let coefficients :=
    (compileCodeProgram ops (rowRun p ps P ambient factor literal owner)).1
  List.ofFn (fun i : Fin (p.R+1) => (readProgram ops.zeroRun.1 coefficients i.val).1)

theorem coefficientRun_eq {r Q d : ℕ} (p : SourceBank.Parameters r Q d)
    (ps : List (ℕ × ℕ)) (P : PackingData (Fin ps.length) (UniversalType r Q 1))
    (ambient factor literal owner : ℕ) :
    coefficientRun (ofParameters p) ps P ambient factor literal owner =
      QueryStreamConstructiveLeaf.coefficientRowRun p ps P ambient factor literal owner := rfl

#print axioms rowRun_correct
#print axioms coefficientRun_eq
#print axioms integerWordRun_correct
#print axioms integerWordRun_eq_represent
#print axioms ofInputsRun_eq
#print axioms ofProducedRun_eq
#print axioms localRun_eq
#print axioms packedRun_eq
#print axioms rowRun_eq

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamSourceRuntime
