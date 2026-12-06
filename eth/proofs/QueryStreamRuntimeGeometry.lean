import QueryStreamRuntimeFactor

/-! Physical coordinate selection and full signature keys from runtime geometry.
No native execution witness, semantic bank or chosen representative enters
the executable functions. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedSource

open OAI SqrtLog LayoutProgram LeafProgram LeafHeadSetupProgram
open Subexp MulticolorTypes
open SignatureTupleSource QueryStreamConstructiveLeaf
open QueryStreamConstructivePacking

/-- The addressed plan contains the owner of every incidence. Admit only
    plans whose owner indices are all within the original ambient domain. -/
structure RuntimeGeometry (s : LeafHeadSetupProgram.Native.Inputs) where
  positiveColors : 0 < s.r
  ownersBound : ∀ j : Fin s.D,
    (s.plans.get (Fin.cast s.plans_length.symm j)).1 < s.n

def geometryRun (s : LeafHeadSetupProgram.Native.Inputs) :
    Option (RuntimeGeometry s) :=
  if hr : 0 < s.r then
    if h : ∀ j : Fin s.D, (s.plans.get (Fin.cast s.plans_length.symm j)).1 < s.n then
      some ⟨hr,h⟩
    else none
  else none

namespace RuntimeGeometry

variable {s : LeafHeadSetupProgram.Native.Inputs}

def owner (g : RuntimeGeometry s) (j : Fin s.D) : Fin s.n :=
  ⟨(s.plans.get (Fin.cast s.plans_length.symm j)).1,g.ownersBound j⟩

theorem owner_val (g : RuntimeGeometry s) (j : Fin s.D) :
    (g.owner j).val = (s.plans.get (Fin.cast s.plans_length.symm j)).1 := rfl

def planOwner (g : RuntimeGeometry s) (j : Fin s.plans.length) : Fin s.n :=
  g.owner (Fin.cast s.plans_length j)

/-- Decode the original physical one-hot word rather than choosing a head
    from an existential packing certificate. -/
def headRun (g : RuntimeGeometry s) (i : Fin s.Q) (v : Fin s.n) : Fin s.r :=
  decodeWordRun (Q := s.Q) g.positiveColors (s.rows.getD v.val []) i

theorem headRun_of_word (g : RuntimeGeometry s) (i : Fin s.Q) (v : Fin s.n)
    (w : Word s.r s.Q) (h : s.rows.getD v.val [] = ReadPlan.encodeWord w) :
    g.headRun i v = w i := by
  unfold headRun
  rw [h, decodeWordRun_encode]

def selectedRun (s : LeafHeadSetupProgram.Native.Inputs) (depth : ℕ) : List ℕ :=
  selectedHeads s.n s.rows s.low (s.node.val*s.r+depth)

def sizeRun (s : LeafHeadSetupProgram.Native.Inputs) (depth : ℕ) : ℕ :=
  (selectedRun s depth).length

/-- Compute every integer constraint row, with its original owner-fiber
    sum. No lossy projection or hash of the full signature is used. -/
def matrixRun (g : RuntimeGeometry s) (depth : ℕ) :
    Fin s.D → Fin (sizeRun s depth) → ℤ :=
  fun j i => LayoutProducedMatrix.literalNat s.packing g.owner s.height.length s.R s.node
    j.val ((selectedRun s depth).get i)

def keyRun (g : RuntimeGeometry s) (depth : ℕ) (rank : Fin (2^sizeRun s depth)) :
    Fin s.D → ℤ :=
  AttainedSignatures.integerKey (g.matrixRun depth) rank

/-- The original physical factor selector, including neutral factor IDs. -/
def factorIdsRun (s : LeafHeadSetupProgram.Native.Inputs) (g : Fin s.r) : List ℕ :=
  LeafHeadFactorsProgram.chosenIds
    (LeafHeadFactorsProgram.predicate s.rows s.n (s.node.val*s.r+g.val)) s.N

theorem factorIdsRun_eq (s : LeafHeadSetupProgram.Native.Inputs) (g : Fin s.r) :
    factorIdsRun s g = QueryVisitorHead.factorIds s g := rfl

/-- The original loader's owner mapping is uniquely fixed by its plans. -/
theorem owner_eq (src : ProducedSource) (g : RuntimeGeometry src.input) :
    g.owner = src.owner := by
  funext j
  apply Fin.ext
  rw [owner_val, src.plans_eq]
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact src.owners_eq j

theorem keyRun_eq (src : ProducedSource) (g : RuntimeGeometry src.input)
    (depth : ℕ) (rank : Fin (2^sizeRun src.input depth)) :
    g.keyRun depth rank = src.key depth rank := by
  unfold keyRun ProducedSource.key matrixRun SignatureTupleLoader.integerMatrix
  rw [owner_eq src g]

/-- A complete runtime leaf consumes only geometry, masks, and ranks.
    The same selected IDs drive both the integer gate and factor product. -/
def numericalLeafRun {t d : ℕ} (g : RuntimeGeometry s) (q : RuntimeFactor s t d)
    (H E U : Finset (Fin s.n)) (high : H → Bool)
    (rep : (k : Fin s.r) → Fin (2^sizeRun s k.val)) :=
  q.leafRun H E U high (g.headRun s.node)
    (fun k => selectedRun s k.val)
    (fun _ => HeadIdentifierProgram.chosenIds_bound _ _)
    (fun k j i => g.matrixRun k.val (Fin.cast s.plans_length j) i)
    rep (factorIdsRun s)

/-- Bind the runtime leaf to the previously verified original emission.
    The source-alignment certificate is used only in the theorem. -/
theorem numericalLeafRun_eq (src : ProducedSource) {t d : ℕ}
    (g : RuntimeGeometry src.input) (q : RuntimeFactor src.input t d)
    (H E U : Finset (Fin src.input.n)) (high : H → Bool)
    (facts : QueryVisitorHead.SourceFacts src.input q.semantic H
      g.planOwner src.owner g.headRun)
    (rep : (k : Fin src.input.r) → Fin (2^sizeRun src.input k.val)) :
    g.numericalLeafRun q H E U high rep =
      producedLeafRun src q.semantic H E U high g.planOwner g.headRun facts rep := by
  unfold numericalLeafRun producedLeafRun
  rw [q.leafRun_eq]
  have ho := owner_eq src g
  unfold matrixRun SignatureTupleLoader.integerMatrix
  rw [ho]
  rfl

#print axioms owner_eq
#print axioms keyRun_eq
#print axioms numericalLeafRun_eq

end RuntimeGeometry

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedSource
