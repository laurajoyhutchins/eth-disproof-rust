import GirRobustRetrievalPacket

/-!
DRAFT ONLY: Mazor--Pass, ECCC TR26-347 (2026).
Every sorry is a named open obligation, not an admitted production theorem.
Do not import this module into a qualified executable or proof root.
-/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

-- Section 5, Theorem 8: close the actual existing packet implementation.
def pascalRow : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let row := pascalRow n
    List.zipWith (· + ·) (0 :: row) (row ++ [0])

def choose (n j : Nat) : Nat := (pascalRow n)[j]?.getD 0

def choosePrefix (n d : Nat) : Nat :=
  (List.range (d+1)).foldl (fun acc j => acc + choose n j) 0

def compactBudgetOK (k d p q : Nat) : Bool :=
  decide (0 < k ∧ 0 < p ∧ 2*p < q ∧ d < k ∧
    q * (choosePrefix (2*k) d * packetWidth k) ≤ p * choose (2*k) k ∧
    (q-p)*k ≤ q*(d+1))

def relativeDistanceCutoff (k p q : Nat) : Nat := k - (p*k/q) - 1

theorem weight_layer_length_eq_choose (n j : Nat) :
    ((words n).filter (fun s => weight s == j)).length = choose n j := by
  sorry

theorem addresses_length_eq_central_choose (k : Nat) :
    (addresses k).length = choose (2*k) k := by
  sorry

theorem hintKeys_length_eq_choosePrefix (n d : Nat) :
    (hintKeys n d).length = choosePrefix n d := by
  sorry

theorem compactBudgetOK_eq_budgetOK (k d p q : Nat) :
    compactBudgetOK k d p q = budgetOK k d p q := by
  sorry

theorem two_pow_le_width_mul_central_choose (k : Nat) :
    2^(2*k) ≤ (2*k+1)*choose (2*k) k := by
  sorry

theorem relativeDistanceCutoff_lt_and_distance_bound (k p q : Nat)
    (hk : 0 < k) (hp : 0 < p) (hq : 2*p < q) :
    relativeDistanceCutoff k p q < k ∧
    (q-p)*k ≤ q*(relativeDistanceCutoff k p q+1) := by
  sorry

-- Integer-only eventual tail bound. Stronger analytic Chernoff estimates
-- can prove this, but the executable selector needs precisely this inequality.
theorem advice_bit_budget_eventually (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    ∃ K : Nat, 0 < K ∧ ∀ k : Nat, K ≤ k →
      q * (choosePrefix (2*k) (relativeDistanceCutoff k p q) * packetWidth k)
        ≤ p * choose (2*k) k := by
  sorry

theorem exists_admitted_retrieval_parameters (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    ∃ k : Nat, budgetOK k (relativeDistanceCutoff k p q) p q = true := by
  sorry

-- A bounded implementation is deliberately exposed as a candidate search:
-- selecting a sufficient bound and proving it sufficient remain separate.
def findAdmittedHalfWidth (p q limit : Nat) : Option Nat :=
  (List.range (limit+1)).find? (fun k => compactBudgetOK k (relativeDistanceCutoff k p q) p q)

theorem findAdmittedHalfWidth_sound (p q limit k : Nat) :
    findAdmittedHalfWidth p q limit = some k →
      budgetOK k (relativeDistanceCutoff k p q) p q = true := by
  sorry

theorem findAdmittedHalfWidth_complete (p q limit : Nat) :
    (∃ k : Nat, k ≤ limit ∧ budgetOK k (relativeDistanceCutoff k p q) p q = true) →
      ∃ k : Nat, findAdmittedHalfWidth p q limit = some k := by
  sorry

theorem hintAt_add (db : List Mask) (f g : Mask → Int) (s : Mask) :
    hintAt db (fun t => f t + g t) s = hintAt db f s + hintAt db g s := by
  sorry

theorem hintAt_mul (db : List Mask) (f : Mask → Int) (s : Mask) (z : Int) :
    hintAt db (fun t => z * f t) s = z * hintAt db f s := by
  sorry

theorem decodeTable_add (k d : Nat) (s : Mask) (a b : List Int)
    (f g : (t : Mask) → d < miss s t → Int)
    (ha : a.length = (hintKeys (2*k) d).length)
    (hb : b.length = a.length) :
    decodeTable k d s (List.zipWith (· + ·) a b) (fun t h => f t h + g t h) =
      decodeTable k d s a f + decodeTable k d s b g := by
  sorry

theorem decodeTable_mul (k d : Nat) (s : Mask) (a : List Int)
    (f : (t : Mask) → d < miss s t → Int) (z : Int) :
    decodeTable k d s (a.map (z * ·)) (fun t h => z * f t h) =
      z * decodeTable k d s a f := by
  sorry

-- Section 3/5.1: finite graph, address placement and exact block construction.
structure Graph where
  n : Nat
  m : Nat
  edges : List (Fin m × Fin n)

abbrev Edge (G : Graph) := Fin G.m × Fin G.n
abbrev Incidence (G : Graph) := {e : Edge G // e ∈ G.edges}
abbrev Address (g u : Nat) := Fin u → Fin g
abbrev Assignment (G : Graph) := Fin G.n → Int

def degree3 (G : Graph) : Prop :=
  G.edges.Nodup ∧
  (∀ i : Fin G.m, (G.edges.filter (fun e => e.1 == i)).length ≤ 3) ∧
  (∀ j : Fin G.n, (G.edges.filter (fun e => e.2 == j)).length ≤ 3)

structure Placement (G : Graph) (g u : Nat) where
  reader : Fin G.m → Address g u
  variable : Fin G.n → Address g u

def distance {g u : Nat} (a b : Address g u) : Nat :=
  ((List.finRange u).filter (fun i => a i != b i)).length

def clusterSize {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) : Nat :=
  ((List.finRange G.n).filter (fun j => c.variable j a == s)).length

def pairCount {G : Graph} {g u : Nat} (c : Placement G g u)
    (w t : Address g u) : Nat :=
  (G.edges.filter (fun e =>
    (List.finRange u).all (fun a =>
      c.reader e.1 a == w a && c.variable e.2 a == t a))).length

theorem edges_length_le_three_mul_variables (G : Graph) (h : degree3 G) :
    G.edges.length ≤ 3*G.n := by
  sorry

-- Builder must implement cyclic variable addresses and round-robin reader
-- coloring within sorted neighbor-address multisets (not classical choice).
structure PlacementBuilder (g u : Nat) where
  build : (G : Graph) → Placement G g u

theorem exists_balanced_placement_builder (g u : Nat) (hg : 2 ≤ g) (hu : 0 < u) :
    ∃ B : PlacementBuilder g u, ∃ C : Nat, ∀ G : Graph, degree3 G →
      (∀ a s, g * clusterSize (B.build G) a s ≤ G.n + C) ∧
      (∀ w t, (g^u)^2 * pairCount (B.build G) w t ≤ 3*G.n + C) := by
  sorry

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

theorem exists_unique_compatible_copy_colors (g k : Nat) (s : Position k)
    (w t : Address g (2*k)) :
    ∃ l : Colors g (2*k),
      (∀ a, copyReader l s.val a = w a) ∧
      (∀ a, copyVariable l s.val a = t a) ∧
      (∀ l' : Colors g (2*k),
        (∀ a, copyReader l' s.val a = w a) →
        (∀ a, copyVariable l' s.val a = t a) → l' = l) := by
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

-- Exact decoder interface of Definition 5; hints are integer-linear, and
-- the bit encoding is injective on the image of binary assignments.
def binary {G : Graph} (x : Assignment G) : Prop :=
  ∀ j, x j = 0 ∨ x j = 1

structure Scheme (G : Graph) (g u : Nat) where
  placement : Placement G g u
  r : Nat
  b : Nat
  hlen : Nat
  hint : Fin r → Assignment G → Fin hlen → Int
  encode : (Fin hlen → Int) → List Bool
  adviceTerm : Incidence G → (Fin r → Fin hlen → Int) → Int
  coefficient : Incidence G → Fin G.n → Int

def sumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

def prodInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc * f x) 1

def decode {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → Fin S.hlen → Int)
    (x : Assignment G) : Int :=
  S.adviceTerm e eta + sumInt (List.finRange G.n) (fun j => S.coefficient e j * x j)

def LinearHint {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  ∀ c x y z i, S.hint c (fun j => x j + z*y j) i =
    S.hint c x i + z*S.hint c y i

def ValidScheme {G : Graph} {g u : Nat} (S : Scheme G g u)
    (p q C : Nat) : Prop :=
  LinearHint S ∧
  (∀ e eta theta z, S.adviceTerm e (fun c i => eta c i + z*theta c i) =
    S.adviceTerm e eta + z*S.adviceTerm e theta) ∧
  q*S.r*S.b ≤ p*G.n ∧
  (∀ c x, binary x → (S.encode (S.hint c x)).length = S.b) ∧
  (∀ c c' x y, binary x → binary y →
    S.encode (S.hint c x) = S.encode (S.hint c' y) →
    S.hint c x = S.hint c' y) ∧
  (∀ e x, decode S e (fun c => S.hint c x) x = x e.val.2) ∧
  (∀ a s, g*clusterSize S.placement a s ≤ G.n+C) ∧
  (∀ e j, S.coefficient e j ≠ 0 →
    q*distance (S.placement.reader e.val.1) (S.placement.variable j) ≤ p*u) ∧
  (∀ e j a, S.coefficient e j ≠ 0 →
    S.placement.variable j a = S.placement.reader e.val.1 a ∨
    S.placement.variable j a = S.placement.variable e.val.2 a) ∧
  (∀ c a, ∃ s t : Fin g, ∀ x y : Assignment G,
    (∀ j, S.placement.variable j a = s ∨ S.placement.variable j a = t → x j = y j) →
    S.hint c x = S.hint c y)

-- Small N must be handled explicitly, not hidden by the O(1) copy term.
structure GIRBuilder (g u : Nat) where
  build : (G : Graph) → Scheme G g u

theorem exists_two_local_GIR_builder (p q g : Nat) (hp : 0 < p)
    (hq : 2*p < q) (hg : 2 ≤ g) :
    ∃ u : Nat, 0 < u ∧ ∃ B : GIRBuilder g u, ∃ C : Nat,
      ∀ G : Graph, degree3 G → ValidScheme (B.build G) p q C := by
  sorry

-- Section 4: explicit coefficient ownership and weighted counting contracts.
abbrev Exponent (u : Nat) := Fin u → Nat
abbrev Polynomial (u : Nat) := List (Exponent u × Int)

def coeff {u : Nat} (P : Polynomial u) (v : Exponent u) : Int :=
  sumInt P (fun term =>
    if (List.finRange u).all (fun a => term.1 a == v a) then term.2 else 0)

def totalDegree {u : Nat} (v : Exponent u) : Nat :=
  (List.finRange u).foldl (fun acc a => acc + v a) 0

def owner {u : Nat} (v : Exponent u) (κ : Nat) : Option (Fin u) :=
  (List.finRange u).find? (fun a => v a ≤ κ)

theorem exists_coordinate_le_of_totalDegree_lt {u : Nat} (hu : 0 < u)
    (v : Exponent u) (κ : Nat) (h : totalDegree v < u*(κ+1)) :
    ∃ a : Fin u, v a ≤ κ := by
  sorry

theorem coordinate_le_of_owner_eq_some {u : Nat} (v : Exponent u) (κ : Nat) (a : Fin u) :
    owner v κ = some a → v a ≤ κ := by
  sorry

theorem exists_owner_of_coordinate_le {u : Nat} (v : Exponent u) (κ : Nat) :
    (∃ a : Fin u, v a ≤ κ) → ∃ a : Fin u, owner v κ = some a := by
  sorry

def oneEval {u : Nat} (P : Polynomial u) : Int := sumInt P Prod.snd

-- Reference Boolean counting, independent of the fast candidate.
structure Problem where
  graph : Graph
  predicate : Fin graph.m → Assignment graph → Bool

def predicateLocal (P : Problem) : Prop :=
  ∀ i x y, (∀ j, (i,j) ∈ P.graph.edges → x j = y j) →
    P.predicate i x = P.predicate i y

def maskAssignment (G : Graph) (s : Mask) : Assignment G :=
  fun j => if s[j.val]?.getD false then 1 else 0

def referenceCount (P : Problem) : Nat :=
  ((words P.graph.n).filter (fun s =>
    (List.finRange P.graph.m).all (fun i => P.predicate i (maskAssignment P.graph s)))).length

-- Function fields are intentionally unimplemented, rather than disguised
-- as fast definitions using brute-force referenceCount. Their definitions
-- and source fidelity must be discharged by later implementation.
structure CountingPipeline (P : Problem) (g u : Nat) (S : Scheme P.graph g u) where
  adviceCandidates : List (Fin S.r → Fin S.hlen → Int)
  partialCandidates : Fin u → List (Fin S.r → Fin S.hlen → Int)
  marked : (Fin S.r → Fin S.hlen → Int) → Polynomial u
  truncated : (Fin S.r → Fin S.hlen → Int) → Fin u → Nat → Polynomial u
  owned : (Fin S.r → Fin S.hlen → Int) → Nat → Polynomial u
  run : Nat → Nat

def fibreCount (P : Problem) {g u : Nat} (S : Scheme P.graph g u)
    (eta : Fin S.r → Fin S.hlen → Int) : Nat :=
  ((words P.graph.n).filter (fun s =>
    let x := maskAssignment P.graph s
    (List.finRange P.graph.m).all (fun i => P.predicate i x) &&
    (List.finRange S.r).all (fun c =>
      (List.finRange S.hlen).all (fun h => S.hint c x h == eta c h)))).length

def adviceComplete {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) : Prop :=
  A.adviceCandidates.Nodup ∧
  ∀ x, binary x → (fun c => S.hint c x) ∈ A.adviceCandidates

theorem sum_advice_fibre_counts_eq_referenceCount {P : Problem} {g u : Nat}
    {S : Scheme P.graph g u} (A : CountingPipeline P g u S)
    (h : adviceComplete A) :
    sumInt A.adviceCandidates (fun eta => (fibreCount P S eta : Int)) =
      (referenceCount P : Int) := by
  sorry

-- Explicit contracts for sections 4.2--4.5. These are obligations on a
-- candidate, not universally true assertions about arbitrary pipelines.
def markedCorrect {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) : Prop :=
  ∀ eta ∈ A.adviceCandidates, oneEval (A.marked eta) = (fibreCount P S eta : Int)

def degreeBound {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) (κ : Nat) : Prop :=
  ∀ eta ∈ A.adviceCandidates, ∀ v, coeff (A.marked eta) v ≠ 0 →
    totalDegree v < u*(κ+1)

def truncationCorrect {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) (κ : Nat) : Prop :=
  ∀ eta ∈ A.adviceCandidates, ∀ a v,
    coeff (A.truncated eta a κ) v =
      if v a ≤ κ then coeff (A.marked eta) v else 0

def ownershipCorrect {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) (κ : Nat) : Prop :=
  ∀ eta ∈ A.adviceCandidates, ∀ v,
    coeff (A.owned eta κ) v =
      sumInt (List.finRange u) (fun a =>
        if owner v κ == some a then coeff (A.truncated eta a κ) v else 0)

theorem owned_coeff_eq_marked_coeff {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) (κ : Nat) (hu : 0 < u)
    (hd : degreeBound A κ) (ht : truncationCorrect A κ)
    (ho : ownershipCorrect A κ) (eta : Fin S.r → Fin S.hlen → Int)
    (he : eta ∈ A.adviceCandidates) (v : Exponent u) :
    coeff (A.owned eta κ) v = coeff (A.marked eta) v := by
  sorry

def runCorrectByConstruction {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) (κ : Nat) : Prop :=
  (A.run κ : Int) = sumInt A.adviceCandidates (fun eta => oneEval (A.owned eta κ))

theorem run_eq_referenceCount_of_pipeline_contracts {P : Problem} {g u : Nat} {S : Scheme P.graph g u}
    (A : CountingPipeline P g u S) (κ : Nat) (hu : 0 < u)
    (ha : adviceComplete A) (hm : markedCorrect A) (hd : degreeBound A κ)
    (ht : truncationCorrect A κ) (ho : ownershipCorrect A κ)
    (hr : runCorrectByConstruction A κ) :
    A.run κ = referenceCount P := by
  sorry

-- Additional constructive obligations for the source stages.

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

-- A multilinear truth table expansion: each term selects a subset of
-- actual incident variables exactly once; signed coefficients are Int.
abbrev Factor (G : Graph) := List (List (Fin G.n) × Int)

def evalFactor {G : Graph} (f : Factor G) (x : Assignment G) : Int :=
  sumInt f (fun t => t.2 * prodInt t.1 x)

def factorSupported {G : Graph} (i : Fin G.m) (f : Factor G) : Prop :=
  ∀ t ∈ f, t.1.Nodup ∧ ∀ j ∈ t.1, (i,j) ∈ G.edges

structure FactorBuilder (P : Problem) where
  factors : Fin P.graph.m → Factor P.graph

theorem exists_supported_multilinear_predicate_factors (P : Problem) (hd : degree3 P.graph)
    (hl : predicateLocal P) :
    ∃ B : FactorBuilder P, ∀ i, factorSupported i (B.factors i) ∧
      ∀ x, binary x →
        evalFactor (B.factors i) x = if P.predicate i x then 1 else 0 := by
  sorry

def markWeight {g u : Nat} (reader variable : Address g u)
    (t : Fin u → Int) : Int :=
  prodInt (List.finRange u) (fun a => if reader a = variable a then 1 else t a)

def markedInput {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → HintVector S.hlen)
    (t : Fin u → Int) (x : Assignment G) : Int :=
  S.adviceTerm e eta + sumInt (List.finRange G.n) (fun j =>
    S.coefficient e j * x j *
      markWeight (S.placement.reader e.val.1) (S.placement.variable j) t)

theorem markedInput_one_eq_decode {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → HintVector S.hlen) (x : Assignment G) :
    markedInput S e eta (fun _ => 1) x = decode S e eta x := by
  sorry

-- Coordinate split from (11); both sides have an actual evaluator.
def localInput {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → HintVector S.hlen)
    (a : Fin u) (t : Fin u → Int) (x : Assignment G) : Int :=
  S.adviceTerm e eta + sumInt (List.finRange G.n) (fun j =>
    if S.placement.reader e.val.1 a = S.placement.variable j a then
      S.coefficient e j * x j *
        markWeight (S.placement.reader e.val.1) (S.placement.variable j) t
    else 0)

def remoteInput {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (a : Fin u) (t : Fin u → Int) (x : Assignment G) : Int :=
  sumInt (List.finRange G.n) (fun j =>
    if S.placement.reader e.val.1 a = S.placement.variable j a then 0 else
      S.coefficient e j * x j *
        prodInt (List.finRange u) (fun b =>
          if b = a ∨ S.placement.reader e.val.1 b = S.placement.variable j b
          then 1 else t b))

theorem markedInput_eq_local_add_marked_remote {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → HintVector S.hlen)
    (a : Fin u) (t : Fin u → Int) (x : Assignment G) :
    markedInput S e eta t x = localInput S e eta a t x + t a*remoteInput S e a t x := by
  sorry

theorem localInput_depends_on_reader_cluster {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → HintVector S.hlen)
    (a : Fin u) (t : Fin u → Int) :
    localFunction S.placement a (S.placement.reader e.val.1 a)
      (localInput S e eta a t) := by
  sorry

theorem remoteInput_depends_on_target_cluster {G : Graph} {g u : Nat} (S : Scheme G g u)
    (p q C : Nat) (h : ValidScheme S p q C)
    (e : Incidence G) (a : Fin u) (t : Fin u → Int) :
    localFunction S.placement a (S.placement.variable e.val.2 a)
      (remoteInput S e a t) := by
  sorry

-- Cluster factorization using the same reference assignment enumeration.
-- The executable implementation must enumerate only the local assignments,
-- not the full words list appearing on the left of this identity.
def clusterAssignments {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (s : Fin g) : List (Assignment G) :=
  let js := (List.finRange G.n).filter (fun j => c.variable j a == s)
  (words js.length).map (fun bits j =>
    if c.variable j a = s then
      if bits[(js.idxOf j)]?.getD false then 1 else 0
    else 0)

theorem sum_assignment_products_eq_product_cluster_sums {G : Graph} {g u : Nat} (c : Placement G g u)
    (a : Fin u) (W : Fin g → Assignment G → Int)
    (h : ∀ s, localFunction c a s (W s)) :
    sumInt (words G.n) (fun bits =>
      prodInt (List.finRange g) (fun s => W s (maskAssignment G bits))) =
    prodInt (List.finRange g) (fun s => sumInt (clusterAssignments c a s) (W s)) := by
  sorry

-- Section 6, Lemma 10: occurrence copies plus directed implication cycles.
-- A separate multiplier accounts for declared-but-unused variables.
structure CNF where
  n : Nat
  clauses : List (List (Fin n × Bool))

def cnfCount (F : CNF) : Nat :=
  ((words F.n).filter (fun bits =>
    F.clauses.all (fun C =>
      C.any (fun l => bits[l.1.val]?.getD false == l.2)))).length

def width3 (F : CNF) : Prop := ∀ C ∈ F.clauses, C.length ≤ 3

def occurrences (F : CNF) (j : Fin F.n) : Nat :=
  (F.clauses.foldl (fun acc C => acc + (C.filter (fun l => l.1 == j)).length) 0)

structure OccurrenceReduction where
  output : CNF
  unused : Nat

theorem assignment_constant_of_cyclic_implications (n : Nat) (hn : 0 < n)
    (x : Fin n → Bool)
    (h : ∀ j : Fin n, x j = true →
      x ⟨(j.val+1)%n, Nat.mod_lt _ hn⟩ = true) :
    ∀ i j, x i = x j := by
  sorry

-- The candidate must be implemented by occurrence indexing and cycles;
-- existence is an interface target, not an executable reduction.
theorem exists_count_preserving_occurrence_reduction :
    ∃ reduce : CNF → OccurrenceReduction, ∀ F : CNF, width3 F →
      width3 (reduce F).output ∧
      (∀ j, occurrences (reduce F).output j ≤ 3) ∧
      (reduce F).output.n ≤ 3*F.clauses.length ∧
      cnfCount F = 2^(reduce F).unused * cnfCount (reduce F).output := by
  sorry

-- Section 4.6 and Remark 9. Count actual loop domains before bounding
-- arithmetic, allocation, lookup, construction and all intermediate widths.
def lowSubsets (n κ : Nat) : Nat := choosePrefix n κ

def loopEnvelope (n g u r b κ C : Nat) : Nat :=
  2^(r*b) * 2^(r*b) * u * lowSubsets (3*n) κ *
    g * 2^((n+C+g-1)/g) * (3*n+1)^u

theorem lowSubsets_mono (m n κ : Nat) (h : m ≤ n) :
    lowSubsets m κ ≤ lowSubsets n κ := by
  sorry

theorem monomial_box_size_eq_pow (u n : Nat) :
    ((List.range (3*n+1)).length)^u = (3*n+1)^u := by
  sorry

theorem adviceCandidates_length_le_pow_bits {P : Problem} {g u : Nat}
    {S : Scheme P.graph g u} (A : CountingPipeline P g u S)
    (hn : A.adviceCandidates.Nodup)
    (hc : ∀ eta ∈ A.adviceCandidates, ∀ c : Fin S.r,
      ∃ x : Assignment P.graph, binary x ∧ eta c = S.hint c x)
    (he : ∀ c x, binary x → (S.encode (S.hint c x)).length = S.b)
    (hi : ∀ c c' x y, binary x → binary y →
      S.encode (S.hint c x) = S.encode (S.hint c' y) →
      S.hint c x = S.hint c' y) :
    A.adviceCandidates.length ≤ 2^(S.r*S.b) := by
  sorry

theorem partialCandidates_length_le_pow_bits {P : Problem} {g u : Nat}
    {S : Scheme P.graph g u} (A : CountingPipeline P g u S) (a : Fin u)
    (hn : (A.partialCandidates a).Nodup)
    (hc : ∀ eta ∈ A.partialCandidates a, ∀ c : Fin S.r,
      ∃ x : Assignment P.graph, binary x ∧ eta c = S.hint c x)
    (he : ∀ c x, binary x → (S.encode (S.hint c x)).length = S.b)
    (hi : ∀ c c' x y, binary x → binary y →
      S.encode (S.hint c x) = S.encode (S.hint c' y) →
      S.hint c x = S.hint c' y) :
    (A.partialCandidates a).length ≤ 2^(S.r*S.b) := by
  sorry

-- Mathematical target for bounded-occurrence inputs. Do not attach it
-- to an unconstrained Nat-valued meter or a reference brute-force evaluator.
def bounded3 (F : CNF) : Prop :=
  width3 F ∧ ∀ j, occurrences F j ≤ 3

structure FiniteParameters where
  g : Nat
  u : Nat
  r : Nat
  b : Nat
  κ : Nat
  slack : Nat

def envelope (n : Nat) (p : FiniteParameters) : Nat :=
  loopEnvelope n p.g p.u p.r p.b p.κ p.slack

-- Fixed-rate mathematical bound for the counting loops, not construction.
-- Parameters may depend on n via actual scheme dimensions r and slack;
-- g,u and slack here are uniform constants for the selected rate.
theorem exists_fixed_parameters_for_exponential_rate_bound (epsDen : Nat) (he : 0 < epsDen) :
    ∃ p q g u C D B : Nat, 0 < p ∧ 2*p < q ∧
      2 ≤ g ∧ 0 < u ∧ 0 < B ∧
      ∀ n r b κ : Nat, q*r*b ≤ p*n → q*κ ≤ 3*p*n →
        loopEnvelope n g u r b κ C ≤ B*(n+1)^D*2^((n+epsDen-1)/epsDen) := by
  sorry

-- These are final interface predicates, not assertions of their existence.
-- Instantiate on the same concrete execution only after operational metering
-- and the source-to-Rust refinement are available.
def exactCounter (run : CNF → Nat) : Prop :=
  ∀ F : CNF, bounded3 F → run F = cnfCount F

def uniformBitBound (bitCost : CNF → Nat) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q →
    ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, bounded3 F →
      bitCost F ≤ C * (F.n + F.clauses.length + 1)^d *
        2^((p*F.n + q-1)/q)

-- Remaining non-propositional construction gaps: implement the complete
-- bounded counter, give an operational bit trace for that implementation,
-- prove totality and uniformBitBound for that trace, then lift with the
-- occurrence reduction and the repository's existing disjoint sparsifier.
-- Corollary 12 is decision ETH; exact counting requires disjoint branches.

end GIR.ProofObligations
