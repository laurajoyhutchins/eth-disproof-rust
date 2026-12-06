import QueryStreamConstructivePacking
import QueryStreamProducedBytes
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryHeadSourceFacts
import OAI.Algorithms.SubexponentialSAT.Subexp.RawIdEncoding

/-! A data constructor for the same addressed source used by the signed
evaluator. The selected first/tail words are inputs to this stage, not
chosen witnesses. Ready denotes source-format validity, not a claimed
native execution trace. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamAddressedSource

open SqrtLog LeafParametersProgram LeafHeadSetupProgram
open MulticolorTypes Subexp Subexp.ConstructivePacking
open QueryStreamConstructivePacking QueryStreamProducedBytes
open SignatureTupleSourceAlignment
open scoped BigOperators

/-- Same numerical packing problem, without the upstream noncomputable
    wrapper. Proof fields are obtained from the original guarded model. -/
def problemRun (q : LeafQueryFrontend.Query) (k : ℕ) (hg : Guard (q.input k)) :
    PackingCallerProgram.Problem where
  scopes := q.scopeRows
  n := BinaryArithmetic.toNat q.ambient
  mask := q.forward
  mask_le := by simp [LeafQueryFrontend.Query.forward,LeafQueryFrontend.highMask]
  r := (produce (q.input k)).r
  Q := (produce (q.input k)).Q
  s := (produce (q.input k)).epsilonDen
  hr := lt_of_lt_of_le (by decide : 0 < 2) (produce_r_ge_two _)
  hQ := by have h := hg.2.2.2.2.2.2.1; omega
  hs := produce_epsilonDen_pos _ hg.2.2.2.1

theorem problemRun_eq (q : LeafQueryFrontend.Query) (k : ℕ) (hg : Guard (q.input k)) :
    problemRun q k hg = LeafProgram.Query.packingProblem q k hg := rfl

section Inputs

variable (q : LeafQueryFrontend.Query) (k : ℕ) (hg : Guard (q.input k))
local notation "p" => problemRun q k hg
variable (first : Word (p).r (p).Q) (tail : List (Word (p).r (p).Q))
  (node : Fin (p).Q)
local notation "reference" => Native.queryInputsAddressed q k hg first tail node

/-- Build the same addressed plans and rows. Only the finite type
    enumeration differs computationally: packingRun decodes its bytes. -/
def inputsRun : Native.Inputs where
  n := (p).n
  N := (p).factors
  r := (p).r
  Q := (p).Q
  D := (p).incidences
  R := (produce (q.input k)).R
  occurrence := (q.input k).occurrence
  packing := packingRun p first tail
  node := node
  plans := PackingIncidenceInput.addressedEntries q.scopeRows (p).n q.forward
  rows := ((p).words first tail).map Subexp.ReadPlan.encodeWord
  low := q.forward.map Bool.not
  height := unary (TailInterval.intervalStart (produce (q.input k)).r
    (produce (q.input k)).Q (produce (q.input k)).R)
  width := unary (1+2*(TailInterval.intervalStart (produce (q.input k)).r
    (produce (q.input k)).Q (produce (q.input k)).R)*(produce (q.input k)).R+
      (produce (q.input k)).Q)
  plans_length := (reference).plans_length
  rows_length := (reference).rows_length
  rows_width := (reference).rows_width
  height_le := (reference).height_le
  width_boot := (reference).width_boot
  width_node := (reference).width_node
  fiber_degree := (reference).fiber_degree

theorem inputsRun_eq : inputsRun q k hg first tail node = reference := by
  unfold inputsRun
  dsimp only
  rw [packingRun_eq]
  rfl

end Inputs

/-- Serialize exactly the required source masters. Scratch is empty;
    register defaults are not a claim about a prior native endpoint.
    The magnitude offset uses binary digits, not repeated increments. -/
def sourceDataRun (s : Native.Inputs) : Data :=
  ⟨fun _ => false, fun i => match i.val with
    | 128 => unary s.n
    | 129 => unary s.N
    | 130 => unary s.r
    | 131 => unary s.Q
    | 132 => unary (s.Q*s.r)
    | 133 => s.rows.flatten
    | 134 => s.low
    | 135 => s.metadata
    | 136 => LayoutOwnerFiberProgram.stream s.plans
    | 138 => unary s.R
    | 139 => s.height
    | 140 => s.width
    | 141 => Nat.bits s.offset
    | 307 => unary s.node.val
    | _ => []⟩

theorem sourceDataRun_ready (s : Native.Inputs) :
    Native.Ready s (sourceDataRun s) := by
  constructor <;> try rfl
  exact Subexp.RawIdEncoding.value_numericId s.offset

/-- A conservative cap computed from the serialized source itself.
    This is a storage-size bound for these words, not the full evaluator. -/
def sourceBoundRun (s : Native.Inputs) : ℕ :=
  ∑ i : Fin 768, ((sourceDataRun s).stacks i).length

theorem sourceBoundRun_correct (s : Native.Inputs) :
    OAI.Algorithms.SubexponentialSAT.SubexpSetupStorage.WordBound
      (sourceBoundRun s) (sourceDataRun s) := by
  intro i
  unfold sourceBoundRun
  exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

section Produced

variable (q : LeafQueryFrontend.Query) (k : ℕ) (hg : Guard (q.input k))
local notation "p" => problemRun q k hg
variable (first : Word (p).r (p).Q) (tail : List (Word (p).r (p).Q))
  (node : Fin (p).Q)
local notation "s" => inputsRun q k hg first tail node
local notation "owner" => ProducedQueryRank.owner p
local notation "reference" => Native.queryInputsAddressed q k hg first tail node

/-- Construct the numerical source record without any input Ready,
    WordBound, plans/owner, or H-cache witness. Its source facts are the
    existing addressed facts, rather than independent supplied matrices. -/
def producedSourceRun : SignatureTupleSource.ProducedSource where
  input := s
  source := sourceDataRun s
  ready := sourceDataRun_ready s
  bound := sourceBoundRun s
  bounded := sourceBoundRun_correct s
  rows := query_rows_length q k hg first tail node
  owner := owner
  plans := fun i => (s).plans.get (Fin.cast (s).plans_length.symm i)
  plans_eq := (List.ofFn_get (s).plans).symm.trans (List.ofFn_congr (s).plans_length _)
  owners_eq := by
    intro i
    have h := plans_owner q k hg first tail node (Fin.cast (s).plans_length.symm i)
    change ((s).plans.get (Fin.cast (s).plans_length.symm i)).1 = (owner i).val
    have he : owner (Fin.cast (s).plans_length (Fin.cast (s).plans_length.symm i)) =
        owner i := Fin.ext rfl
    exact h.trans (congrArg Fin.val he)
  addressRegisters := fun _ => false
  dimensionRegisters := fun _ => false
  cacheRegisters := fun _ => false
  cacheWords := cacheWordsRun s
  cache := cacheWordsRun_correct s

local notation "src" => producedSourceRun q k hg first tail node

theorem producedSourceRun_provenance :
    (src).input = reference ∧ (src).source = sourceDataRun s ∧
      (src).cacheWords = cacheWordsRun s ∧ (src).owner = owner :=
  ⟨inputsRun_eq q k hg first tail node,rfl,rfl,rfl⟩

/-- Reference identity with the original addressed factory for the same
    serialized input, computed cap and constructive cache. -/
theorem producedSourceRun_eq :
    src = QueryHeadSourceFacts.addressedSource q k hg first tail node
      (sourceDataRun reference) (sourceDataRun_ready reference)
      (sourceBoundRun reference) (sourceBoundRun_correct reference)
      (fun _ => false) (fun _ => false) (fun _ => false)
      (cacheWordsRun reference) (cacheWordsRun_correct reference) := by
  unfold producedSourceRun QueryHeadSourceFacts.addressedSource
  rw [inputsRun_eq]
  rfl

end Produced

#print axioms problemRun_eq
#print axioms inputsRun_eq
#print axioms sourceDataRun_ready
#print axioms sourceBoundRun_correct
#print axioms producedSourceRun_provenance
#print axioms producedSourceRun_eq

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamAddressedSource
