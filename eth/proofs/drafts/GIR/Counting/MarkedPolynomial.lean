import GIR.Counting.AdviceFibres
import GIR.Algebra.CoefficientPartition
import GIR.Algebra.Multilinear

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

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
    (h : HasTwoLocalDecoder S)
    (e : Incidence G) (a : Fin u) (t : Fin u → Int) :
    localFunction S.placement a (S.placement.variable e.val.2 a)
      (remoteInput S e a t) := by
  sorry

/-- Sparse list operations used for the reference polynomial specification.
    Repeated exponent vectors are interpreted by summing their coefficients. -/
def polyConst {u : Nat} (z : Int) : Polynomial u := [(fun _ => 0, z)]

def polyMul {u : Nat} (P Q : Polynomial u) : Polynomial u :=
  P.flatMap fun p => Q.map fun q => (fun a => p.1 a + q.1 a, p.2*q.2)

def polyScale {u : Nat} (z : Int) (P : Polynomial u) : Polynomial u :=
  P.map fun p => (p.1, z*p.2)

def markedInputPolynomial {G : Graph} {g u : Nat} (S : Scheme G g u)
    (e : Incidence G) (eta : Fin S.r → HintVector S.hlen)
    (x : Assignment G) : Polynomial u :=
  polyConst (S.adviceTerm e eta) ++
    (List.finRange G.n).map (fun j =>
      (fun a => if S.placement.reader e.val.1 a = S.placement.variable j a then 0 else 1,
       S.coefficient e j * x j))

def markedFactorPolynomial {P : Problem} {g u : Nat} (S : Scheme P.graph g u)
    (i : Fin P.graph.m) (eta : Fin S.r → HintVector S.hlen)
    (x : Assignment P.graph) : Polynomial u :=
  (multilinearExpansion P i).flatMap fun term =>
    polyScale term.2 (term.1.foldl (fun acc j =>
      if h : (i,j) ∈ P.graph.edges then
        polyMul acc (markedInputPolynomial S ⟨(i,j),h⟩ eta x)
      else []) (polyConst 1))

/-- Specification only: the full marked sum over assignments in an advice
    fibre. The fast contraction must never evaluate this global sum. -/
def markedReferencePolynomial {P : Problem} {g u : Nat} (S : Scheme P.graph g u)
    (eta : Fin S.r → HintVector S.hlen) : Polynomial u :=
  (words P.graph.n).flatMap fun bits =>
    let x := maskAssignment P.graph bits
    if (List.finRange S.r).all (fun c =>
      (List.finRange S.hlen).all (fun h => S.hint c x h == eta c h)) then
      (List.finRange P.graph.m).foldl
        (fun acc i => polyMul acc (markedFactorPolynomial S i eta x)) (polyConst 1)
    else []

theorem oneEval_markedReferencePolynomial_eq_fibreCount {P : Problem} {g u : Nat}
    (S : Scheme P.graph g u) (hlocal : predicateLocal P)
    (hexact : HasExactRetrieval S) (eta : Fin S.r → HintVector S.hlen) :
    oneEval (markedReferencePolynomial S eta) = (fibreCount P S eta : Int) := by
  sorry

theorem markedReferencePolynomial_degree_bound {P : Problem} {g u : Nat}
    (S : Scheme P.graph g u) (hd : degree3 P.graph) (p q κ : Nat)
    (hu : 0 < u) (hq : 0 < q) (hκ : 3*p*P.graph.n < q*(κ+1))
    (hgeo : HasGeographicLocality S p q)
    (eta : Fin S.r → HintVector S.hlen) (v : Exponent u)
    (hv : coeff (markedReferencePolynomial S eta) v ≠ 0) :
    totalDegree v < u*(κ+1) := by
  sorry

end GIR.ProofObligations
