import GIR.Counting.Problem
import GIR.Geography.Retrieval

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

def fibreCount (P : Problem) {g u : Nat} (S : Scheme P.graph g u)
    (eta : Fin S.r → Fin S.hlen → Int) : Nat :=
  ((words P.graph.n).filter (fun s =>
    let x := maskAssignment P.graph s
    (List.finRange P.graph.m).all (fun i => P.predicate i x) &&
    (List.finRange S.r).all (fun c =>
      (List.finRange S.hlen).all (fun h => S.hint c x h == eta c h)))).length

/-- Parse one full vector of fixed-size advice blocks. Refuse any block
    that fails its canonical roundtrip. No assignment is enumerated. -/
def parseAdviceVector {G : Graph} {g u : Nat} (S : Scheme G g u)
    (bits : Mask) : Option (Fin S.r → Fin S.hlen → Int) :=
  let blocks := (List.finRange S.r).map fun c =>
    let block := (bits.drop (c.val*S.b)).take S.b
    match S.decodeHint block with
    | none => none
    | some eta => if S.encode eta == block then some eta else none
  if bits.length == S.r*S.b && blocks.all Option.isSome then
    some (fun c => (blocks[c.val]?.getD none).getD (fun _ => 0))
  else none

def enumerateAdvice {G : Graph} {g u : Nat} (S : Scheme G g u) :
    List (Fin S.r → Fin S.hlen → Int) :=
  (words (S.r*S.b)).filterMap (parseAdviceVector S)

theorem enumerateAdvice_length_le_pow_bits {G : Graph} {g u : Nat} (S : Scheme G g u) :
    (enumerateAdvice S).length ≤ 2^(S.r*S.b) := by
  sorry

def adviceComplete {G : Graph} {g u : Nat} {S : Scheme G g u}
    (candidates : List (Fin S.r → Fin S.hlen → Int)) : Prop :=
  candidates.Nodup ∧ ∀ x, binary x → (fun c => S.hint c x) ∈ candidates

theorem enumerateAdvice_complete {G : Graph} {g u : Nat} (S : Scheme G g u)
    (h : HasAdviceCodec S) : adviceComplete (S := S) (enumerateAdvice S) := by
  sorry

theorem sum_advice_fibre_counts_eq_referenceCount {P : Problem} {g u : Nat}
    {S : Scheme P.graph g u} (candidates : List (Fin S.r → Fin S.hlen → Int))
    (h : adviceComplete (S := S) candidates) :
    sumInt candidates (fun eta => (fibreCount P S eta : Int)) =
      (referenceCount P : Int) := by
  sorry
-- If a coordinate has just one color in a block, the second restriction
-- is zero, not a second copy of the same assignment.
def restrict {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) (x : Assignment G) : Assignment G :=
  fun j => if c.variable j a = s then x j else 0

def restrictOther {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) (x : Assignment G) : Assignment G :=
  fun j => if c.variable j a = s then 0 else x j

theorem restrict_and_restrictOther_binary {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) (x : Assignment G) (h : binary x) :
    binary (restrict c a s x) ∧ binary (restrictOther c a s x) := by
  sorry

theorem hint_eq_restrict_add_restrictOther {G : Graph} {g u : Nat} (S : Scheme G g u)
    (h : LinearHint S) (c : Fin S.r) (a : Fin u) (s : Fin g)
    (x : Assignment G) (i : Fin S.hlen) :
    S.hint c x i = S.hint c (restrict S.placement a s x) i +
      S.hint c (restrictOther S.placement a s x) i := by
  sorry

abbrev HintVector (h : Nat) := Fin h → Int

def indicator {h : Nat} (x y : HintVector h) : Int :=
  if (List.finRange h).all (fun i => x i == y i) then 1 else 0

theorem indicator_add_eq_sum_product_indicators {h : Nat} (gamma : List (HintVector h))
    (x y eta : HintVector h) (hn : gamma.Nodup) (hx : x ∈ gamma) :
    indicator (fun i => x i + y i) eta =
      sumInt gamma (fun t => indicator x t * indicator y (fun i => eta i - t i)) := by
  sorry

def localFunction {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) (f : Assignment G → Int) : Prop :=
  ∀ x y, (∀ j, c.variable j a = s → x j = y j) → f x = f y

theorem hint_restrictOther_local_of_two_cluster_support {G : Graph} {g u : Nat} (S : Scheme G g u)
    (c : Fin S.r) (a : Fin u) (s t : Fin g) (i : Fin S.hlen)
    (hs : ∀ x y : Assignment G,
      (∀ j, S.placement.variable j a = s ∨ S.placement.variable j a = t → x j = y j) →
      S.hint c x = S.hint c y) :
    localFunction S.placement a t
      (fun x => S.hint c (restrictOther S.placement a s x) i) := by
  sorry

end GIR.ProofObligations
