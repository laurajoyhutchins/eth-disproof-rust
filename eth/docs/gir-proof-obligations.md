# GIR proof obligations (draft)

Continues merged PR #528, following Mazor–Pass ECCC TR26-347. The original
verified RIR modules are unchanged. The draft lives under
`eth/proofs/drafts/GIR/`; it is not a production import root.

## Dependency order

1. `GIR.RobustRetrieval.Parameters`
2. `GIR.Algebra.FiniteFolds`
3. `GIR.Algebra.LinearOperators`
4. `GIR.Geography.IncidenceGraph`
5. `GIR.Geography.Placement`
6. `GIR.Geography.Embedding`
7. `GIR.Geography.Retrieval`
8. `GIR.Algebra.CoefficientPartition`
9. `GIR.Counting.Problem`
10. `GIR.Algebra.Multilinear`
11. `GIR.Counting.AdviceFibres`
12. `GIR.Counting.MarkedPolynomial`
13. `GIR.Counting.ClusterContraction`
14. `GIR.Counting.Algorithm`
15. `GIR.Reduction.Occurrence`
16. `GIR.Complexity.CombinatorialBounds`
17. `GIR.Complexity.Uniformity`

The optional `GIR.Algebra.MathlibSpecification` bridges the executable
Pascal representation to Nat.choose and introduces the standard
MvPolynomial interpretation. Compile it separately with the pinned Mathlib
environment; additional coefficient and LinearMap refinement lemmas remain.

## Construction-first changes

- Explicit parameter candidate and admission obligation, no classical choice.
  The conservative half-width 32*q^5 is an unproved candidate, justified
  provisionally by a Chernoff tail estimate and polynomial bound on exp.
- Concrete cyclic placement and reader-type rank; separate balance bounds.
- Explicit inverse of the RIR coordinate swap.
- Independent named scheme predicates bundled by a Prop structure.
- Möbius expansion over local truth tables.
- Coefficientwise marked reference polynomial (exponential specification,
  never evaluated by the intended fast algorithm).
- Concrete coefficient ownership and signed accumulation; refuse negative
  output rather than silently clamp.
- Concrete occurrence indexing and implication-cycle reduction.
- Split exactness, combinatorial loop bound and uniform bit-cost target.

## Remaining implementation boundaries

The packed incidence layout, integer retrieval operators and full packet
advice enumeration now have definitions. The dependent Embedding conversion
(capacity, total locate, inverse entry), universal budget/small-instance
builder, advice completeness and actual fast cluster contraction remain
open. Finish those obligations, rational scalar extension, local contraction
and the source coefficient identity. Then prove
actual bit widths, allocation, operational cost and a constructive uniform
parameter schedule. The core CNF and graph scaffolds still need bridges to
the pinned SAT representation and disjoint sparsifier. General #SAT and Rust
refinement are not established. The fixed-rate envelope is not a runtime
theorem. No new theorem is claimed to be proved.

The contraction interface has only a truncated-polynomial callback. Both
full and partial advice candidates come from the concrete canonical packet
enumerator, and the algorithm computes ownership and signed totals itself.

## Replay

Restore the pinned Lean 4.34.1 environment. Compile the four existing RIR
and codec modules into a temporary LEAN_PATH as documented in
`eth/docs/gir-robust-retrieval.md`. Then, from eth/proofs/drafts, compile
the modules in the order above into the same output tree, preserving their
module paths. Finally compile GirProofObligations.lean. The Mathlib bridge
requires the pinned Mathlib environment. All intentional sorry declarations
must be discharged before qualification.

No Lean elaboration was performed for this refactoring. Treat all new
definitions and statements as candidates until the pinned compiler checks
them. Do not import this root into production or claim an ETH result.
