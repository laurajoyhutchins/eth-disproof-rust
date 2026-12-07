import GIR.Geography.Placement
import GIR.RobustRetrieval.Parameters

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

abbrev Position (k : Nat) := {s : Mask // s ∈ addresses k}
abbrev Colors (g u : Nat) := Address g u × Address g u

def copyVariable {g u : Nat} (l : Colors g u) (s : Mask) (a : Fin u) : Fin g :=
  if s[a.val]?.getD false then l.2 a else l.1 a

def copyReader {g u : Nat} (l : Colors g u) (s : Mask) (a : Fin u) : Fin g :=
  if s[a.val]?.getD false then l.1 a else l.2 a

def compatible {G : Graph} {g k : Nat} (c : Placement G g (2*k))
    (l : Colors g (2*k)) (s : Position k) (e : Incidence G) : Prop :=
  (∀ a, copyVariable l s.val a = c.variable e.val.2 a) ∧
  (∀ a, copyReader l s.val a = c.reader e.val.1 a)

/-- Invert the per-coordinate swap at a specified RIR position. -/
def compatibleCopyColors {g k : Nat} (s : Position k)
    (w t : Address g (2*k)) : Colors g (2*k) :=
  (fun a => if s.val[a.val]?.getD false then w a else t a,
   fun a => if s.val[a.val]?.getD false then t a else w a)

theorem compatibleCopyColors_reader_variable {g k : Nat} (s : Position k)
    (w t : Address g (2*k)) :
    (∀ a, copyReader (compatibleCopyColors s w t) s.val a = w a) ∧
    (∀ a, copyVariable (compatibleCopyColors s w t) s.val a = t a) := by
  sorry

theorem compatibleCopyColors_unique {g k : Nat} (s : Position k)
    (w t : Address g (2*k)) (l : Colors g (2*k))
    (hr : ∀ a, copyReader l s.val a = w a)
    (hv : ∀ a, copyVariable l s.val a = t a) :
    l = compatibleCopyColors s w t := by
  sorry

structure Embedding (G : Graph) (g k : Nat) where
  placement : Placement G g (2*k)
  r : Nat
  colors : Fin r → Colors g (2*k)
  locate : Incidence G → Fin r × Position k
  entry : Fin r → Position k → Option (Incidence G)

def embeddingValid {G : Graph} {g k : Nat} (E : Embedding G g k) : Prop :=
  (∀ e, E.entry (E.locate e).1 (E.locate e).2 = some e) ∧
  (∀ c s e, E.entry c s = some e → E.locate e = (c,s) ∧
    compatible E.placement (E.colors c) s e)

theorem reader_variable_distance_le_of_distant_slots {G : Graph} {g k d p q : Nat}
    (E : Embedding G g k) (h : embeddingValid E)
    (hb : budgetOK k d p q = true)
    (c : Fin E.r) (s t : Position k) (e f : Incidence G)
    (he : E.entry c s = some e) (hf : E.entry c t = some f)
    (hr : d < miss s.val t.val) :
    q * distance (E.placement.reader e.val.1) (E.placement.variable f.val.2)
      ≤ p * (2*k) := by
  sorry

theorem variable_color_eq_reader_or_target_of_same_copy {G : Graph} {g k : Nat}
    (E : Embedding G g k) (h : embeddingValid E)
    (c : Fin E.r) (s t : Position k) (e f : Incidence G)
    (he : E.entry c s = some e) (hf : E.entry c t = some f)
    (a : Fin (2*k)) :
    E.placement.variable f.val.2 a = E.placement.reader e.val.1 a ∨
    E.placement.variable f.val.2 a = E.placement.variable e.val.2 a := by
  sorry
def slotValue {G : Graph} {g k : Nat} (E : Embedding G g k)
    (c : Fin E.r) (s : Position k) (x : Assignment G) : Int :=
  match E.entry c s with
  | none => 0
  | some e => x e.val.2

theorem slotValue_locate_eq_assignment {G : Graph} {g k : Nat} (E : Embedding G g k)
    (h : embeddingValid E) (e : Incidence G) (x : Assignment G) :
    slotValue E (E.locate e).1 (E.locate e).2 x = x e.val.2 := by
  sorry

theorem slotValue_nonneg_le_one_of_binary {G : Graph} {g k : Nat} (E : Embedding G g k)
    (x : Assignment G) (h : binary x) (c : Fin E.r) (s : Position k) :
    0 ≤ slotValue E c s x ∧ slotValue E c s x ≤ 1 := by
  sorry

/-- Numeric address encoding, inverse to cyclic base-g digits. -/
def addressIndex {g u : Nat} (w : Address g u) : Nat :=
  (List.finRange u).foldl (fun acc a => acc + (w a).val*g^a.val) 0

def sameAddressPair {G : Graph} {g u : Nat} (P : Placement G g u)
    (e f : Edge G) : Bool :=
  addressIndex (P.reader e.1) == addressIndex (P.reader f.1) &&
  addressIndex (P.variable e.2) == addressIndex (P.variable f.2)

/-- Rank in the address-pair bucket. Valid for duplicate-free incidence lists. -/
def incidenceRank {G : Graph} {g u : Nat} (P : Placement G g u)
    (e : Edge G) : Nat :=
  ((G.edges.take (G.edges.idxOf e)).filter (sameAddressPair P e)).length

structure PackedSlot (G : Graph) where
  edge : Edge G
  copyIndex : Nat
  position : Mask

/-- One repeated block contains every ordered color pair. A bucket's rank
    determines its block and mask; the mask determines the unique colors. -/
def packIncidence {G : Graph} {g k : Nat} (P : Placement G g (2*k))
    (e : Edge G) : Option (PackedSlot G) :=
  let L := (addresses k).length
  let rank := incidenceRank P e
  match (addresses k)[rank % L]? with
  | none => none
  | some s =>
    let l : Colors g (2*k) :=
      (fun a => if s[a.val]?.getD false then P.reader e.1 a else P.variable e.2 a,
       fun a => if s[a.val]?.getD false then P.variable e.2 a else P.reader e.1 a)
    some ⟨e, (rank/L)*g^(4*k) + addressIndex l.1*g^(2*k) + addressIndex l.2, s⟩

def packedLayout (G : Graph) (g k : Nat) (hg : 0 < g) : List (PackedSlot G) :=
  G.edges.filterMap (packIncidence (buildPlacement G g (2*k) hg))

theorem packedLayout_length_eq_edges (G : Graph) (g k : Nat) (hg : 0 < g) :
    (packedLayout G g k hg).length = G.edges.length := by
  sorry

theorem packedLayout_slots_nodup (G : Graph) (g k : Nat) (hg : 0 < g)
    (hd : degree3 G) :
    ((packedLayout G g k hg).map (fun s => (s.copyIndex,s.position))).Nodup := by
  sorry

-- Enumerate one copy per ordered pair of colors, repeat the block rho
-- times and place each incidence in its bucket's first unoccupied slot.
-- Constants may depend on g,k but never on the input graph.
structure EmbeddingBuilder (g k : Nat) where
  build : (G : Graph) → Embedding G g k

theorem exists_capacity_bounded_embedding_builder (g k : Nat) (hg : 2 ≤ g) (hk : 0 < k) :
    ∃ B : EmbeddingBuilder g k, ∃ C : Nat, ∀ G : Graph, degree3 G →
      embeddingValid (B.build G) ∧
      (addresses k).length * (B.build G).r ≤ 3*G.n + C ∧
      (∀ a s, g*clusterSize (B.build G).placement a s ≤ G.n+C) := by
  sorry

theorem total_advice_bits_le_budget_of_copy_capacity (p q L b C : Nat) (hp : 0 < p)
    (h : 4*q*b ≤ p*L) :
    ∀ n r : Nat, C ≤ n → L*r ≤ 3*n+C → q*r*b ≤ p*n := by
  sorry

end GIR.ProofObligations
