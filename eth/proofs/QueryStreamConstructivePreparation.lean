import OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafQueryFrontendCore
import OAI.Algorithms.SubexponentialSAT.SqrtLog.PackingIncidenceInputAddressed

/-!
# Constructive CNF and query preparation

The original literal order, ambient coordinates, hash scopes, high mask,
neutral incidences and parameter schedule are retained. Hash selection and
marked-query scheduling are upstream obligations; this module does not
supply a counting oracle or silently replace the sparse query with brute force.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructivePreparation

open SAT SqrtLog LeafQueryFrontend
open scoped BigOperators

/-- Normalize the original typed formula without discarding unused ambient
    variables. The executable normalization is the original list program. -/
def normalizeRun {n : ℕ} (F : CNF (Fin n)) : ExecQuantitativeSparsify.Formula n :=
  ExecCNF.normalize Literal.negate (ExecQuantitativeSparsify.formulaList F)

theorem normalizeRun_eval {n : ℕ} (F : CNF (Fin n)) (x : Assignment (Fin n)) :
    CNF.eval x (ExecCNF.formulaSet (normalizeRun F)) =
      CNF.eval x (ExecCNF.formulaSet (ExecQuantitativeSparsify.formulaList F)) :=
  ExecCNF.eval_normalize x _

/-- Little-endian encoding via the original executable carry operation.
    This simple reference constructor takes n increments, not a bit-time
    optimal conversion; the arguments are ambient and clause counts. -/
def natWord : ℕ → List Bool
  | 0 => []
  | k+1 => BinaryArithmetic.add (natWord k) [true]

@[simp] theorem natWord_value (k : ℕ) :
    BinaryArithmetic.toNat (natWord k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natWord, ih]

/-- The ordered source clause codes used by the frontend's raw scope parser. -/
def clauseCodes {n : ℕ} (source : ExecQuantitativeSparsify.Formula n) :
    List (List ℕ) :=
  source.map (fun c => c.map Encoding.literalCode)

def clauseWords {n : ℕ} (source : ExecQuantitativeSparsify.Formula n) :
    List (List Bool) :=
  (clauseCodes source).map (Encoding.encodeList Encoding.encodeNat)

@[simp] theorem clauseWords_length {n : ℕ} (source : ExecQuantitativeSparsify.Formula n) :
    (clauseWords source).length = source.length := by
  simp [clauseWords, clauseCodes]

/-- Build the query from the source formula, actual selected hash rows and
    optional marked index. The types prevent out-of-range clause IDs. -/
def queryRun {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) : Query where
  clauses := clauseWords source
  codes i := (clauseCodes source)[i.val]'(by simpa [clauseWords] using i.isLt)
  rows := rows
  mark := mark
  index := mark.elim [] (fun i => Encoding.encodeNat i.val)
  width := List.replicate (Nat.size (3*source.length)+1) false
  modulus := natWord source.length
  ambient := natWord n

theorem queryRun_ambient {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    BinaryArithmetic.toNat (queryRun source rows mark).ambient = n := by
  simp [queryRun]

theorem queryRun_clauseCount {n : ℕ} (source : ExecQuantitativeSparsify.Formula n)
    (rows : HashScopeProgram.RawTable.Rows (clauseWords source).length)
    (mark : Option (Fin (clauseWords source).length)) :
    BinaryArithmetic.toNat (queryRun source rows mark).modulus =
      (queryRun source rows mark).clauses.length := by
  simp [queryRun]

/-- Numeric and addressed incidence inputs use the actual frontend functions.
    Guard failure is exposed as a distinct result, not a claimed sparse run. -/
structure PreparedQuery where
  input : LeafParametersProgram.Input
  parameters : LeafParametersProgram.Parameters
  scopes : List (List ℕ)
  highMask : List Bool
  entries : List (ℕ × ℕ)
  dispatch : LeafParametersProgram.Dispatch

def prepareRun (q : Query) (k : ℕ) : PreparedQuery :=
  { input := q.input k
    parameters := LeafParametersProgram.produce (q.input k)
    scopes := q.scopeRows
    highMask := q.forward
    entries := PackingIncidenceInput.addressedEntries q.scopeRows
      (BinaryArithmetic.toNat q.ambient) q.forward
    dispatch := LeafParametersProgram.dispatch (q.input k) }

theorem prepareRun_precision (q : Query) (k : ℕ) :
    (prepareRun q k).input.clauses * 2^(prepareRun q k).input.ambient <
      3^(prepareRun q k).parameters.t :=
  LeafParametersProgram.precision_sufficient (q.input k).ambient (q.input k).clauses

theorem prepareRun_field (q : Query) (k : ℕ) :
    (prepareRun q k).parameters.Q < 3^(prepareRun q k).parameters.d :=
  LeafParametersProgram.extensionDegree_sufficient _

theorem prepareRun_sparse_iff (q : Query) (k : ℕ) :
    (prepareRun q k).dispatch = .sparse ↔ LeafParametersProgram.Guard (q.input k) :=
  LeafParametersProgram.dispatch_sparse_iff _

theorem prepareRun_hermite (q : Query) (k : ℕ)
    (h : (prepareRun q k).dispatch = .sparse) :
    (prepareRun q k).input.width * (prepareRun q k).parameters.R *
      (2*(prepareRun q k).input.factors+3*((prepareRun q k).parameters.t-1)+1) <
        (prepareRun q k).parameters.Q * (prepareRun q k).parameters.J :=
  LeafParametersProgram.guard_hermite _ ((prepareRun_sparse_iff q k).mp h)

theorem prepareRun_addressed_order (q : Query) (k : ℕ) :
    LayoutOwnerFiberProgram.stream (prepareRun q k).entries =
      ProgramEncoding.encodeRecords (PackingIncidenceProgram.planAlphabet
        (PackingIncidenceInput.Install.plans q.scopeRows
          (BinaryArithmetic.toNat q.ambient) q.forward)) :=
  PackingIncidenceInput.addressedEntries_stream _ _ _

example : BinaryArithmetic.toNat (natWord 0) = 0 := by decide
example : BinaryArithmetic.toNat (natWord 13) = 13 := by decide

#print axioms normalizeRun_eval
#print axioms natWord_value
#print axioms queryRun_ambient
#print axioms queryRun_clauseCount
#print axioms prepareRun_precision
#print axioms prepareRun_field
#print axioms prepareRun_sparse_iff
#print axioms prepareRun_hermite
#print axioms prepareRun_addressed_order

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructivePreparation
