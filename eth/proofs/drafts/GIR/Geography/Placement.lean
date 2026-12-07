import GIR.Geography.IncidenceGraph

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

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

/-- Base-g digits of a cyclic address index, least significant first. -/
def addressOfIndex (g u : Nat) (hg : 0 < g) (i : Nat) : Address g u :=
  fun a => ⟨(i / g^a.val) % g, Nat.mod_lt _ hg⟩

/-- Multiset of neighboring address indices, represented by multiplicities.
    Equal signatures define the reader types; no arbitrary ordering is used. -/
def readerSignature (G : Graph) (g u : Nat) (i : Fin G.m) : List Nat :=
  (List.range (g^u)).map fun t =>
    (G.edges.filter (fun e => e.1 == i && e.2.val % (g^u) == t)).length

def readerTypeRank (G : Graph) (g u : Nat) (i : Fin G.m) : Nat :=
  ((List.finRange G.m).filter (fun j =>
    j.val < i.val && readerSignature G g u j == readerSignature G g u i)).length

/-- Cycle variable addresses; cycle reader addresses independently within
    each reader type. The current list implementation favors clarity. -/
def buildPlacement (G : Graph) (g u : Nat) (hg : 0 < g) : Placement G g u :=
  { variable := fun j => addressOfIndex g u hg j.val
    reader := fun i => addressOfIndex g u hg (readerTypeRank G g u i) }

theorem buildPlacement_cluster_bound (g u : Nat) (hg : 0 < g) :
    ∃ C : Nat, ∀ G : Graph, ∀ a s,
      g * clusterSize (buildPlacement G g u hg) a s ≤ G.n+C := by
  sorry

theorem buildPlacement_pair_count_bound (g u : Nat) (hg : 0 < g) :
    ∃ C : Nat, ∀ G : Graph, degree3 G → ∀ w t,
      (g^u)^2 * pairCount (buildPlacement G g u hg) w t ≤ 3*G.n+C := by
  sorry

end GIR.ProofObligations
