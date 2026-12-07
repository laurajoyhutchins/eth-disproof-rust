import GIR.Geography.Embedding
import GIR.Algebra.FiniteFolds
import GIR.Algebra.LinearOperators

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

structure Scheme (G : Graph) (g u : Nat) where
  placement : Placement G g u
  r : Nat
  b : Nat
  hlen : Nat
  hint : Fin r → Assignment G → Fin hlen → Int
  encode : (Fin hlen → Int) → List Bool
  decodeHint : List Bool → Option (Fin hlen → Int)
  adviceTerm : Incidence G → (Fin r → Fin hlen → Int) → Int
  coefficient : Incidence G → Fin G.n → Int

def decode {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → Fin S.hlen → Int)
    (x : Assignment G) : Int :=
  S.adviceTerm e eta + sumInt (List.finRange G.n) (fun j => S.coefficient e j * x j)

def LinearHint {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  ∀ c x y z i, S.hint c (fun j => x j + z*y j) i =
    S.hint c x i + z*S.hint c y i

def LinearAdviceTerm {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  ∀ e eta theta z, S.adviceTerm e (fun c i => eta c i + z*theta c i) =
    S.adviceTerm e eta + z*S.adviceTerm e theta

def HasAdviceBudget {G : Graph} {g u : Nat} (S : Scheme G g u) (p q : Nat) : Prop :=
  q*S.r*S.b ≤ p*G.n

def HasAdviceCodec {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  (∀ c x, binary x → (S.encode (S.hint c x)).length = S.b) ∧
  (∀ c c' x y, binary x → binary y →
    S.encode (S.hint c x) = S.encode (S.hint c' y) →
    S.hint c x = S.hint c' y) ∧
  (∀ c x, binary x → S.decodeHint (S.encode (S.hint c x)) = some (S.hint c x))

def HasExactRetrieval {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  ∀ e x, decode S e (fun c => S.hint c x) x = x e.val.2

def HasBalancedClusters {G : Graph} {g u : Nat} (S : Scheme G g u) (C : Nat) : Prop :=
  ∀ a s, g*clusterSize S.placement a s ≤ G.n+C

def HasGeographicLocality {G : Graph} {g u : Nat} (S : Scheme G g u)
    (p q : Nat) : Prop :=
  ∀ e j, S.coefficient e j ≠ 0 →
    q*distance (S.placement.reader e.val.1) (S.placement.variable j) ≤ p*u

def HasTwoLocalDecoder {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  ∀ e j a, S.coefficient e j ≠ 0 →
    S.placement.variable j a = S.placement.reader e.val.1 a ∨
    S.placement.variable j a = S.placement.variable e.val.2 a

def HasTwoLocalAdvice {G : Graph} {g u : Nat} (S : Scheme G g u) : Prop :=
  ∀ c a, ∃ s t : Fin g, ∀ x y : Assignment G,
    (∀ j, S.placement.variable j a = s ∨ S.placement.variable j a = t → x j = y j) →
    S.hint c x = S.hint c y

structure ValidScheme {G : Graph} {g u : Nat} (S : Scheme G g u)
    (p q C : Nat) : Prop where
  hintLinear : LinearHint S
  adviceTermLinear : LinearAdviceTerm S
  budget : HasAdviceBudget S p q
  codec : HasAdviceCodec S
  exact : HasExactRetrieval S
  balanced : HasBalancedClusters S C
  geographic : HasGeographicLocality S p q
  decoderLocal : HasTwoLocalDecoder S
  adviceLocal : HasTwoLocalAdvice S

/-- Zero-fill masks outside the public address set. -/
def embeddedValue {G : Graph} {g k : Nat} (E : Embedding G g k)
    (c : Fin E.r) (x : Assignment G) (t : Mask) : Int :=
  if h : t ∈ addresses k then slotValue E c ⟨t,h⟩ x else 0

def embeddedHint {G : Graph} {g k : Nat} (E : Embedding G g k) (d : Nat)
    (c : Fin E.r) (x : Assignment G) (i : Fin (hintKeys (2*k) d).length) : Int :=
  hintAt (addresses k) (embeddedValue E c x) ((hintKeys (2*k) d)[i.val]'i.isLt)

def embeddedAdviceTerm {G : Graph} {g k : Nat} (E : Embedding G g k) (d : Nat)
    (e : Incidence G) (eta : Fin E.r → Fin (hintKeys (2*k) d).length → Int) : Int :=
  let loc := E.locate e
  decodeTable k d loc.2.val (List.ofFn (eta loc.1)) (fun _ _ => 0)

def embeddedCoefficient {G : Graph} {g k : Nat} (E : Embedding G g k) (d : Nat)
    (e : Incidence G) (j : Fin G.n) : Int :=
  let loc := E.locate e
  decodeTable k d loc.2.val (List.replicate (hintKeys (2*k) d).length 0)
    (fun t _ => embeddedValue E loc.1 (fun v => if v = j then 1 else 0) t)

/-- Construct the exact integer operators from the existing RIR decoder,
    by applying its remote component to unit basis vectors. -/
def buildRetrievalScheme {G : Graph} {g k : Nat} (E : Embedding G g k)
    (d : Nat) : Scheme G g (2*k) :=
  { placement := E.placement
    r := E.r
    b := packetLength k d
    hlen := (hintKeys (2*k) d).length
    hint := embeddedHint E d
    encode := fun eta => (List.finRange (hintKeys (2*k) d).length).flatMap fun i =>
      (encodeNat (packetWidth k) (eta i).toNat).val
    decodeHint := fun bits => (decodeAdvice k d bits).map fun vs i =>
      vs[i.val]?.getD 0
    adviceTerm := embeddedAdviceTerm E d
    coefficient := embeddedCoefficient E d }

theorem buildRetrievalScheme_exact {G : Graph} {g k : Nat} (E : Embedding G g k)
    (d : Nat) (h : embeddingValid E) :
    HasExactRetrieval (buildRetrievalScheme E d) := by
  sorry

theorem buildRetrievalScheme_codec {G : Graph} {g k : Nat} (E : Embedding G g k)
    (d : Nat) :
    HasAdviceCodec (buildRetrievalScheme E d) := by
  sorry

theorem buildRetrievalScheme_decoder_local {G : Graph} {g k : Nat} (E : Embedding G g k)
    (d : Nat) (h : embeddingValid E) :
    HasTwoLocalDecoder (buildRetrievalScheme E d) := by
  sorry

theorem buildRetrievalScheme_advice_local {G : Graph} {g k : Nat} (E : Embedding G g k)
    (d : Nat) (h : embeddingValid E) :
    HasTwoLocalAdvice (buildRetrievalScheme E d) := by
  sorry

-- Small N must be handled explicitly, not hidden by the O(1) copy term.
structure GIRBuilder (g u : Nat) where
  build : (G : Graph) → Scheme G g u

theorem exists_two_local_GIR_builder (p q g : Nat) (hp : 0 < p)
    (hq : 2*p < q) (hg : 2 ≤ g) :
    ∃ u : Nat, 0 < u ∧ ∃ B : GIRBuilder g u, ∃ C : Nat,
      ∀ G : Graph, degree3 G → ValidScheme (B.build G) p q C := by
  sorry

end GIR.ProofObligations
