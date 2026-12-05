import OAI.Algorithms.SubexponentialSAT.SqrtLog.Reconstruction
import OAI.Algorithms.SubexponentialSAT.SqrtLog.RingNodeProgramModel

/-!
# Constructive exact count recovery from ordered QueryStream jets

This independent workstream uses the original dense Hermite implementation
over the represented ternary extension ring. The target polynomial and
its coefficient identities occur only in proofs. No interpolation witness
or target value enters the executable recovery.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveRecovery

open OAI SqrtLog SubexpLiftRing SubexpQuarticRing Polynomial
open SubexpSymbolicCost

/-- Exact ordered input: all J coefficients, including zero coefficients. -/
def orderedJets {C : Type*} {Q J : ℕ} (jets : Fin Q → Fin J → C) :
    Fin Q → List C :=
  fun i => List.ofFn (jets i)

theorem orderedJets_length {C : Type*} {Q J : ℕ}
    (jets : Fin Q → Fin J → C) (i : Fin Q) :
    (orderedJets jets i).length = J := by
  simp [orderedJets]

private theorem listCoeff_eq {A : Type*} [CommRing A]
    (xs : List A) (j : ℕ) (hj : j < xs.length) :
    PolynomialAlgorithm.coeff xs j = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (by simpa using hj)

/-- Coefficient equality yields the original Hermite jet predicate directly. -/
theorem orderedJets_hasJets {C A : Type*} [CommRing A] {Q J : ℕ}
    (ops : RepresentedRing C A) (nodes : Fin Q → C)
    (jets : Fin Q → Fin J → C) (target : Polynomial A)
    (h : ∀ i z, ops.decode (jets i z) =
      (target.comp (X + Polynomial.C (ops.decode (nodes i)))).coeff z.val) :
    Reconstruction.HasJets ops nodes J (orderedJets jets) target := by
  apply Reconstruction.hasJets_of_coefficients
  intro i z hz
  rw [PolynomialAlgorithm.coeff_denote]
  rw [listCoeff_eq _ z (by simpa [orderedJets] using hz)]
  simpa [orderedJets] using h i ⟨z, hz⟩

/-- Generate the original nonzero residue nodes, not arbitrary sample points. -/
def nodesRun (t d Q : ℕ) : Fin Q → SqrtLog.RingProgram.Code
    (SqrtLog.RingProgram.ScalarCode 3 t) d :=
  fun i => RingNodeProgram.nodeCode t d (i.val+1)

/-- The original executable Hermite routine, including inverse preparation. -/
def recoverCodeRun (t : ℕ) {d Q J : ℕ} (a : RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (jets : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d) :=
  let ops := SqrtLog.RingProgram.modelProgram t a M cache
  (Reconstruction.run ops (nodesRun t d Q) (3^d) t J (orderedJets jets)).1.headD
    ops.zeroRun.1

/-- Canonical modular readback does not require the input word itself to
    be a canonical residue. The result is always in [0,3^t). -/
def readCountRun (t : ℕ) {d : ℕ} (hd : 0 < d)
    (c : SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d) : ℕ :=
  BinaryArithmetic.toNat (c ⟨0, hd⟩).val % 3^t

theorem readCountRun_correct (t : ℕ) (ht : 0 < t) {d : ℕ} (hd : 0 < d)
    (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (c : SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d) :
    readCountRun t hd c =
      a.decodeCount t ht ((SqrtLog.RingProgram.modelRing t ht hd a M cache).decode c) := by
  unfold readCountRun RingModel.Data.decodeCount
  rw [SqrtLog.RingProgram.modelRing_readBase, SqrtLog.RingProgram.wordValue,
    ZMod.val_natCast]

/-- Recovery from actual ordered code arrays. All semantic assumptions are
    confined to the theorem, not arguments supplying the count at runtime. -/
def recoverCountRun (t : ℕ) {d Q J : ℕ} (hd : 0 < d)
    (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (jets : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d) : ℕ :=
  readCountRun t hd (recoverCodeRun t a M cache jets)

/-- The original node generator certifies the distinct residues; the ring
    supplies nilpotence and its exact residue cardinality. -/
theorem recoverCodeRun_correct (t : ℕ) (ht : 0 < t) {d Q J : ℕ} [NeZero Q]
    (hd : 0 < d) (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t) (hQ : Q < 3^d) (hJ : 0 < J)
    (jets : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d)
    (target : Polynomial (a.O t)) (hdegree : target.natDegree < Q*J)
    (hjets : Reconstruction.HasJets (SqrtLog.RingProgram.modelRing t ht hd a M cache)
      (nodesRun t d Q) J (orderedJets jets) target) :
    (SqrtLog.RingProgram.modelRing t ht hd a M cache).decode
      (recoverCodeRun t a M cache jets) = target.eval 0 := by
  let ops := SqrtLog.RingProgram.modelRing t ht hd a M cache
  have hcard : Fintype.card a.E = 3^d := by
    rw [← Nat.card_eq_fintype_card]
    exact a.residue_cardinality
  have hdistinct : Function.Injective (fun i : Fin Q =>
      a.rho t ht (ops.decode (nodesRun t d Q i))) :=
    RingNodeProgram.generated_residue_injective t ht hd a M cache Q hQ
  have hc := Reconstruction.run_correct ops (nodesRun t d Q) (a.rho t ht)
    (3^d) hcard (3 : a.O t) t (a.prime_power_zero t)
    (fun x hx => (a.rho_eq_zero_iff t ht x).mp hx)
    hdistinct J hJ (orderedJets jets) target hdegree hjets
    (fun i => le_of_eq (orderedJets_length jets i))
  exact Reconstruction.run_head_eq_eval_zero ops (nodesRun t d Q) (3^d) t J
    (orderedJets jets) target hc

/-- Exact natural-number recovery under the original precision inequality. -/
theorem recoverCountRun_correct (t : ℕ) (ht : 0 < t) {d Q J : ℕ} [NeZero Q]
    (hd : 0 < d) (a : RingModel.Data d) (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t) (hQ : Q < 3^d) (hJ : 0 < J)
    (jets : Fin Q → Fin J → SqrtLog.RingProgram.Code
      (SqrtLog.RingProgram.ScalarCode 3 t) d)
    (target : Polynomial (a.O t)) (hdegree : target.natDegree < Q*J)
    (hjets : Reconstruction.HasJets (SqrtLog.RingProgram.modelRing t ht hd a M cache)
      (nodesRun t d Q) J (orderedJets jets) target)
    (count multiplicity ambient : ℕ) (hcount : count ≤ multiplicity*2^ambient)
    (hlarge : multiplicity*2^ambient < 3^t) (hconstant : target.eval 0 = (count : a.O t)) :
    recoverCountRun t hd a M cache jets = count := by
  unfold recoverCountRun
  rw [readCountRun_correct t ht hd a M cache,
    recoverCodeRun_correct t ht hd a M cache hQ hJ jets target hdegree hjets,
    hconstant]
  exact a.decodeCount_natCast t ht (Nat.ne_of_gt hd) count (hcount.trans_lt hlarge)

#print axioms orderedJets_hasJets
#print axioms readCountRun_correct
#print axioms recoverCodeRun_correct
#print axioms recoverCountRun_correct

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveRecovery
