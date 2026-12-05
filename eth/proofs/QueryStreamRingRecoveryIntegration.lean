import QueryStreamConstructiveRing
import QueryStreamConstructiveRecovery

/-!
# Prepared ring to Hermite recovery integration

Compute jets of the explicit polynomial a + b X + c X^2 at the original
generated nodes using the prepared ring arithmetic. These are integration
fixtures, not a CNF-to-jet implementation or an exact SAT counting claim.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamRingRecoveryIntegration

open SqrtLog SubexpLiftRing SubexpSymbolicCost
open QueryStreamConstructiveRing QueryStreamConstructiveRecovery

/-- Supply a natural scalar using only executable represented operations. -/
def scalarRun {C : Type*} (ops : RingProgram C) : ℕ → C
  | 0 => ops.zeroRun.1
  | k+1 => (ops.addRun (scalarRun ops k) ops.oneRun.1).1

def quadraticJets {t d : ℕ} (p : PreparedRing t d) (a b c : ℕ) :
    Fin 2 → Fin 2 → SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d :=
  let ops := arithmeticRun p
  fun i j =>
    let x := nodeRun t d 2 i
    let av := scalarRun ops a
    let bv := scalarRun ops b
    let cv := scalarRun ops c
    if j.val = 0 then
      (ops.addRun av (ops.mulRun x (ops.addRun bv (ops.mulRun cv x).1).1).1).1
    else
      let cx := (ops.mulRun cv x).1
      (ops.addRun bv (ops.addRun cx cx).1).1

def quadraticRecover (t d : ℕ) (ht : 0 < t) (hd : 0 < d) (a b c : ℕ) : ℕ :=
  let p := prepareRun t d ht hd
  recoverCountRun t hd p.model p.modulus p.cache (quadraticJets p a b c)

/-- These fixtures exercise actual generated ring arithmetic, nonzero residue
    nodes, two Taylor coordinates and the original Hermite reconstruction. -/
def fixtures : List (ℕ × ℕ) :=
  [(quadraticRecover 2 1 (by decide) (by decide) 5 2 1, 5),
   (quadraticRecover 2 1 (by decide) (by decide) 0 7 8, 0),
   (quadraticRecover 2 1 (by decide) (by decide) 8 8 8, 8),
   (quadraticRecover 2 2 (by decide) (by decide) 6 5 4, 6),
   (quadraticRecover 3 2 (by decide) (by decide) 23 14 19, 23)]

#eval show IO Unit from do
  for (actual, expected) in fixtures do
    if actual != expected then
      throw (IO.userError s!"ring recovery: expected {expected}, got {actual}")
    IO.println s!"RING_RECOVERY_FIXTURE={actual}/{expected}"
  IO.println "RING_RECOVERY_FIXTURES=5/5"

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamRingRecoveryIntegration
