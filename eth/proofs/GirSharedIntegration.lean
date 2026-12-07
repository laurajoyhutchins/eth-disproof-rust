import GirReduction
import GirContraction
import IndependentLivePortFold
import QueryStreamOuterTotality
import OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify

/-! Use the existing disjoint counting driver, not ordinary OR-only
    sparsification. The leaf service is the new GIR computation.
    The conditional theorems do not claim the GIR leaf is yet universally
    correct or total. The contraction bridge is scalar-only. -/
namespace GIR.SharedIntegration

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open scoped BigOperators

def formulaRun {n : Nat} (F : SAT.CNF (Fin n)) : Counting.Formula :=
  (ExecQuantitativeSparsify.formulaList F).map fun C =>
    C.map fun l => (l.variable.val,l.positive)

/-- Explicit small parameters, for the same finite GIR leaf used in tests. -/
def leafRun {n : Nat} (g k d cap : Nat) (F : SAT.CNF (Fin n)) : Option Nat :=
  Reduction.count3Run g k d cap n (formulaRun F)

/-- The theorem's parameter schedule, with the actual global advice gate
    and no alternate assignment-counting fallback. -/
def admittedLeafRun {n : Nat} (a b g : Nat) (F : SAT.CNF (Fin n)) : Option Nat := do
  let f := formulaRun F
  if !Reduction.validInput n f then none else
  let r := Reduction.reduce n f
  let c ← Counting.admittedRun a b g r.n r.formula
  pure (2^r.unused*c)

/-- Direct reuse of the verified disjoint DFS, including its original
    root potential and normalization. -/
def countSparseRun {n : Nat} (M g k d cap : Nat) (F : SAT.CNF (Fin n)) : Option Nat :=
  QueryStreamTotality.countAutoRun M (leafRun g k d cap) F

def countAdmittedSparseRun {n : Nat} (M a b g : Nat) (F : SAT.CNF (Fin n)) : Option Nat :=
  QueryStreamTotality.countAutoRun M (admittedLeafRun a b g) F

theorem countSparseRun_sound {n : Nat} (M g k d cap : Nat)
    (h : ∀ F : SAT.CNF (Fin n), F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      ∀ c, leafRun g k d cap F = some c → c = SAT.count F)
    (F : SAT.CNF (Fin n)) (c : Nat) (hc : countSparseRun M g k d cap F = some c) :
    c = SAT.count F :=
  QueryStreamTotality.countAutoRun_sound M (leafRun g k d cap) h F c hc

theorem countAdmittedSparseRun_complete {n : Nat} (M a b g : Nat) (hM : 2 ≤ M)
    (h : ∀ F : SAT.CNF (Fin n), F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      admittedLeafRun a b g F = some (SAT.count F)) (F : SAT.CNF (Fin n)) :
    countAdmittedSparseRun M a b g F = some (SAT.count F) :=
  QueryStreamTotality.countAutoRun_complete M hM (admittedLeafRun a b g) h F

/-- Transfer the prior independent-private-block contraction at t=1.
    The missing coefficient-level fiber theorem must establish h for
    the actual cluster sums; this lemma alone does not prove it. -/
theorem scalarContraction {I A P : Type*} [Fintype A]
    (f : I → A → P → Int) (rows : List I) (p : P)
    (u : Nat) (ps : I → Counting.Poly)
    (h : ∀ i, Counting.atOne (ps i) = ∑ a : A, f i a p) :
    Counting.atOne (Counting.product u (rows.map ps)) =
      IndependentETH.LivePortFold.direct f rows p := by
  rw [Counting.product_atOne, List.map_map]
  have he : rows.map (Counting.atOne ∘ ps) =
      rows.map (fun i => ∑ a : A, f i a p) := by
    apply List.map_congr_left
    intro i _
    exact h i
  rw [he, ← IndependentETH.LivePortFold.compact_eq_product]
  exact IndependentETH.LivePortFold.independent_private_fold_correct f rows p

#print axioms countSparseRun_sound
#print axioms countAdmittedSparseRun_complete
#print axioms scalarContraction

end GIR.SharedIntegration
