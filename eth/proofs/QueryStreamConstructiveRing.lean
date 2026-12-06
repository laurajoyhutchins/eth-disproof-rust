import OAI.Algorithms.SubexponentialSAT.SqrtLog.IrreducibleSearchModel
import OAI.Algorithms.SubexponentialSAT.SqrtLog.RingNodeProgramModel

/-!
# Constructive ring setup for QueryStream

Every computational component is produced by the pinned source: the first
irreducible ternary polynomial, binary prime-power modulus, scalar cache,
represented quotient arithmetic, and ordered interpolation nodes. Positivity
proofs do not provide any numerical data.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveRing

open OAI SqrtLog SubexpLiftRing SubexpSymbolicCost

structure PreparedRing (t d : ℕ) where
  model : RingModel.Data d
  modulus : SubexpPreparedQuartic.Modulus 3 t
  cache : SqrtLog.RingProgram.ScalarCache 3 t

/-- The original counted modulus and scalar-cache producers. -/
def prepareRun (t d : ℕ) (ht : 0 < t) (hd : 0 < d) : PreparedRing t d :=
  let M := (SubexpPreparedQuartic.prepareModulus 3 t [true, true]
    (by decide) (by decide)).1
  let cache := (SqrtLog.RingProgram.prepareScalarCache 3 t M ht).1
  ⟨IrreducibleSearch.data hd, M, cache⟩

theorem prepareRun_model (t d : ℕ) (ht : 0 < t) (hd : 0 < d) :
    (prepareRun t d ht hd).model = IrreducibleSearch.data hd := rfl

theorem prepareRun_modulus (t d : ℕ) (ht : 0 < t) (hd : 0 < d) :
    BinaryArithmetic.toNat (prepareRun t d ht hd).modulus.bits = 3^t :=
  (prepareRun t d ht hd).modulus.value

/-- Retain the prepared arithmetic callbacks, including the multiplication
    table, for reuse by the node evaluator and reconstruction. -/
def arithmeticRun {t d : ℕ} (p : PreparedRing t d) :=
  (SqrtLog.RingProgram.modelProgramRun t p.model p.modulus p.cache).1

theorem arithmeticRun_correct {t d : ℕ} (p : PreparedRing t d)
    (ht : 0 < t) (hd : 0 < d) :
    arithmeticRun p =
      (SqrtLog.RingProgram.modelRing t ht hd p.model p.modulus p.cache).program := rfl

/-- The same nonzero residue node order as the original query. -/
def nodeRun (t d Q : ℕ) : Fin Q →
    SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d :=
  fun i => RingNodeProgram.nodeCode t d (i.val+1)

theorem nodeRun_distinct {t d : ℕ} (p : PreparedRing t d)
    (ht : 0 < t) (hd : 0 < d) (Q : ℕ) (hQ : Q < 3^d) :
    Function.Injective (fun i : Fin Q =>
      p.model.rho t ht ((SqrtLog.RingProgram.modelRing t ht hd
        p.model p.modulus p.cache).decode (nodeRun t d Q i))) :=
  RingNodeProgram.generated_residue_injective t ht hd p.model p.modulus p.cache Q hQ

theorem nodeRun_nonzero {t d : ℕ} (p : PreparedRing t d)
    (ht : 0 < t) (hd : 0 < d) (Q : ℕ) (hQ : Q < 3^d) (i : Fin Q) :
    p.model.rho t ht ((SqrtLog.RingProgram.modelRing t ht hd
      p.model p.modulus p.cache).decode (nodeRun t d Q i)) ≠ 0 :=
  RingNodeProgram.generated_residue_ne_zero t ht hd p.model p.modulus p.cache Q hQ i

#print axioms prepareRun_model
#print axioms prepareRun_modulus
#print axioms arithmeticRun_correct
#print axioms nodeRun_distinct
#print axioms nodeRun_nonzero

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveRing
