import Mathlib
import GIR.RobustRetrieval.Parameters
import GIR.Algebra.CoefficientPartition

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval
open scoped BigOperators

/-- Bridge the executable Pascal row to the standard binomial coefficient. -/
theorem choose_eq_nat_choose (n j : Nat) : choose n j = Nat.choose n j := by
  sorry

/-- Interpret sparse list terms in the standard multivariate polynomial ring. -/
noncomputable def toMvPolynomial {u : Nat} (P : Polynomial u) : MvPolynomial (Fin u) Int :=
  P.foldl (fun acc term => acc +
    MvPolynomial.C term.2 * ∏ a : Fin u, (MvPolynomial.X a)^(term.1 a)) 0

end GIR.ProofObligations
