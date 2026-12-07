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
    S.hint c x = S.hint c' y)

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

-- Small N must be handled explicitly, not hidden by the O(1) copy term.
structure GIRBuilder (g u : Nat) where
  build : (G : Graph) → Scheme G g u

theorem exists_two_local_GIR_builder (p q g : Nat) (hp : 0 < p)
    (hq : 2*p < q) (hg : 2 ≤ g) :
    ∃ u : Nat, 0 < u ∧ ∃ B : GIRBuilder g u, ∃ C : Nat,
      ∀ G : Graph, degree3 G → ValidScheme (B.build G) p q C := by
  sorry

end GIR.ProofObligations
