# GIR coefficient algebra and cluster expansion qualification

Independent [run 47839844820](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47839844820),
job 146700287024, exact source head cf66b10a9284044722fad69c406cf062bd80b0cd: success.
Pinned Lean 4.34.1 core-only replay: 24 modules, 192 printed axiom checks.
Only propext, Quot.sound, Classical.choice (or subsets); no sorryAx,
additional axioms or evaluation panics. Twenty new printed checks.

| Module | Qualified Git blob |
| --- | --- |
| GirCoefficientAlgebra | d138df4bb51d0c4dfd44cb2d3ae0d4d1cd0542d4 |
| GirClusterExpansion | 42b247a8c2dafa34689a316ace38d9cb6afd76fd |

## Established against actual execution

- observe, coeff and PolyEq interpret arbitrary signed sparse lists,
  including repeated exponent keys and exact cancellation.
- observe_insert/add/neg/scalar/mul and coeff_mul establish the
  coefficient semantics of the actual arithmetic; not merely atOne.
- Congruence, associativity, commutativity and both distributive laws
  hold under PolyEq. observe_swap is the finite signed-sum Fubini law.
- ownedSum_observe and contract_observe identify the actual owner
  filter with an integer-linear functional of the actual product.
- clusterSum_expansion is equality of the actual clusterSum and a
  finite sum of the same per-local-assignment contributions, including
  zero on failed localChecks.
- observe_product_expansion and contract_cartesian prove that
  the actual factored cluster product, observed at any coefficient
  functional or the owner filter, equals the Cartesian expansion.
  The large expansion list is a proof-only specification and is not
  called by countPrepared. No existing execution code was changed.

## Boundaries

This is the coefficient-level algebraic contraction identity, not the
complete global-assignment factorization or Theorem 1. Remaining:
prove the local assignment tuple bijection and locality of the actual
linearPart, clausePart and localChecks; relate the advice checks to
unique full/partial advice fibres; prove remote-selection expansion and
truncation, owner completeness and final clause/count semantics.
No resource claim or ETH claim follows yet.

Replay the inherited core-only qualification workflow; it appends
GirCoefficientAlgebra and GirClusterExpansion to the #540 sequence.
The earlier failed runs were proof-tactic failures and are superseded
only at the exact successful source blobs above.
