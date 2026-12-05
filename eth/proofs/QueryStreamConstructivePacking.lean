import OAI.Algorithms.SubexponentialSAT.SqrtLog.PackingCallerProgramModel
import OAI.Algorithms.SubexponentialSAT.SqrtLog.PackingIncidenceInputAddressed

/-!
# Constructive packing enumeration

Decode the original one-hot records instead of choosing their typed
preimages. Keep the source order, weighted selector, and native label
packing unchanged. No new packing heuristic is introduced.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructivePacking

open SqrtLog MulticolorTypes Subexp Subexp.ConstructivePacking
open scoped BigOperators

/-- Total decoding with a bounded color index. Only well-formed original
    records are admitted by the correspondence theorem. -/
def decodeTypeRun {r Q D : ℕ} (hr : 0 < r) (bits : List Bool) :
    UniversalType r Q D :=
  TypeEnumeration.ofWords (fun a t =>
    ⟨(∑ g : Fin r, if bits.getD ((a.val * Q + t.val) * r + g.val) false
        then g.val else 0) % r, Nat.mod_lt _ hr⟩)

theorem decodeTypeRun_encode {r Q D : ℕ} (hr : 0 < r)
    (u : UniversalType r Q D) :
    decodeTypeRun hr (CollisionProgram.encodeType u) = u := by
  calc
    _ = TypeEnumeration.ofWords (CollisionProgram.registerWord u) := by
      unfold decodeTypeRun
      apply congrArg TypeEnumeration.ofWords
      funext a t
      apply Fin.ext
      change (∑ g : Fin r,
        if (CollisionProgram.encodeType u).getD
          ((a.val * Q + t.val) * r + g.val) false then g.val else 0) % r = _
      simp_rw [TypeEnumeration.encodeType_getD]
      simp [Nat.mod_eq_of_lt (CollisionProgram.registerWord u a t).isLt]
    _ = u := TypeEnumeration.ofWords_registerWord u

/-- Decode every byte record in precisely the source's order. -/
def typesRun {r Q : ℕ} (hr : 0 < r) (D : ℕ) :
    List (UniversalType r Q D) :=
  (TypeEnumeration.universalBytes r Q D).map (decodeTypeRun hr)

theorem typesRun_eq {r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q) (D : ℕ) :
    typesRun hr D = TypeEnumeration.typeList hr hQ D := by
  unfold typesRun
  rw [← TypeEnumeration.typeList_bytes hr hQ D, List.map_map]
  simp [Function.comp_def, decodeTypeRun_encode]

/-- All enumeration certificates are proof-only. -/
def finiteTypesRun {r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q) (D : ℕ) :
    FiniteEnumeration (UniversalType r Q D) :=
  ⟨typesRun hr D,
    by rw [typesRun_eq hr hQ]; exact TypeEnumeration.typeList_nodup hr hQ D,
    by intro u; rw [typesRun_eq hr hQ]; exact TypeEnumeration.mem_typeList hr hQ u⟩

theorem finiteTypesRun_eq {r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q) (D : ℕ) :
    finiteTypesRun hr hQ D = PackingCanonicalSpec.types hr hQ D := by
  unfold finiteTypesRun PackingCanonicalSpec.types
  congr 1
  exact typesRun_eq hr hQ D

/-- A word is the head of the depth-zero type. -/
def decodeWordRun {r Q : ℕ} (hr : 0 < r) (bits : List Bool) : Word r Q :=
  (decodeTypeRun (Q := Q) (D := 0) hr bits).head

theorem decodeWordRun_encode {r Q : ℕ} (hr : 0 < r) (w : Word r Q) :
    decodeWordRun hr (ReadPlan.encodeWord w) = w := by
  let u : UniversalType r Q 0 := ⟨w, fun i => Fin.elim0 i⟩
  have he : CollisionProgram.encodeType u = ReadPlan.encodeWord w := by
    rw [ReadPlan.encodeType_eq_words]
    simp [u, List.ofFn_succ, CollisionProgram.registerWord]
  rw [← he]
  exact congrArg UniversalType.head (decodeTypeRun_encode hr u)

/-- The original physical word alphabet, with its original order. -/
def wordsRun {r Q : ℕ} (hr : 0 < r) : List (Word r Q) :=
  (AssignmentAlphabetSemantics.wordBytes r Q).map (decodeWordRun hr)

theorem wordsRun_bytes {r Q : ℕ} (hr : 0 < r) :
    (wordsRun (Q := Q) hr).map ReadPlan.encodeWord =
      AssignmentAlphabetSemantics.wordBytes r Q := by
  unfold wordsRun
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (AssignmentAlphabetSemantics.wordBytes r Q)]
  apply List.map_congr_left
  intro b hb
  obtain ⟨w, rfl⟩ := AssignmentAlphabetSemantics.wordBytes_mem_encode hr b hb
  simp [Function.comp_def, decodeWordRun_encode]

/-- Construct the actual packing with the executable type enumeration and
    the source's addressed label function. -/
def packingRun (p : PackingCallerProgram.Problem)
    (a : Word p.r p.Q) (tail : List (Word p.r p.Q)) :
    PackingData (Fin p.incidences) (UniversalType p.r p.Q 1) :=
  let ws := p.words a tail
  let addr := PackingIncidenceInput.Address.address p.scopes p.n p.mask p.mask_le
    ws (p.words_length a tail)
  ⟨⟨List.finRange p.incidences, List.nodup_finRange _, List.mem_finRange⟩,
    finiteTypesRun p.hr p.hQ 1, LayoutProgram.addressLabel ws addr⟩

theorem packingRun_eq (p : PackingCallerProgram.Problem)
    (a : Word p.r p.Q) (tail : List (Word p.r p.Q)) :
    packingRun p a tail = (p.spec a tail).suffix.packing := by
  unfold packingRun PackingCallerProgram.Problem.spec
    LayoutProgram.NativePacking.addressSpec LayoutProgram.NativePacking.Spec.suffix
    LayoutProgram.PackLabels.Spec.packing
  simp only [finiteTypesRun_eq]
  rfl

#print axioms decodeTypeRun_encode
#print axioms typesRun_eq
#print axioms finiteTypesRun_eq
#print axioms decodeWordRun_encode
#print axioms wordsRun_bytes
#print axioms packingRun_eq

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructivePacking
