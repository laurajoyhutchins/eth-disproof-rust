# Prepared retrieval and small-instance qualification

Base #536: 63700e306694c58d52fe6ce73b240fb2ffc93a15.
The existing allocation, coefficient preparation and countPrepared are unchanged.
The direct branch and scheduledRun are additional executable entry points.

## Exact qualification receipt

Independent GitHub Actions [run 47766714467](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47766714467)
(job 146453461217, success) replayed all 18 modules using Lean 4.34.1,
commit 5045d0056413266e57c625dcd7c365b10e377c52 and the exact
SHA-256 pinned release archive. Qualification head: 9d0e35ef47928099fb4f5921b3ff7b9f656fd2d3.
No Mathlib, upstream dependencies, sorryAx, or evaluation panics.
The same source blobs are promoted here from draft to regular module paths.

| Module | Verified Git blob |
| --- | --- |
| GirOccupiedLookup | e954f4a0535c50e2b9f37f724601d371bdd38b37 |
| GirIndexedBlocks | d5427f381587acc472625098cc64c1d8ae595d51 |
| GirPreparedRetrieval | 545c471ff23441de2645c711c2ba2bfc97f36776 |
| GirSmallInstance | 60b0c4eb616e8d91cbbcb620d7e24e6eb283667d |

The 19 printed axiom checks across GirIndexedBlocks, GirPreparedRetrieval,
and GirSmallInstance contain only standard foundational axioms
(propext, Classical.choice, Quot.sound or subsets). GirOccupiedLookup
adds five previously qualified checks. The complete dependency graph
was independently replayed. Historical candidate comments in the exact
blobs predate this successful qualification; this receipt supersedes them.

Replay with the pinned compiler on PATH, a temporary output directory,
and LEAN_PATH set to that output directory. From eth/proofs:

```sh
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out"
for m in QueryStreamFixedBlocks GirRobustRetrieval GirRobustRetrievalTable GirRobustRetrievalPacket GirBinomial GirAdviceBound GirEmbedding GirLinear GirGeographicCount GirContraction GirPlacementBalance GirIncidenceBalance GirPlacementAdmission GirPreparedSupport GirOccupiedLookup GirIndexedBlocks GirPreparedRetrieval GirSmallInstance; do
  git hash-object "$m.lean"
  lean -o "$out/$m.olean" "$m.lean" > "$out/log" 2>&1 || { cat "$out/log"; exit 1; }
  cat "$out/log"
  if grep -E 'sorryAx|declaration uses .sorry.|PANIC|invalid index' "$out/log"; then exit 1; fi
done
```

## Established

- Occupied slot lookup, zero fill, weighted sum reindexing, exact
  advice lookup and removal of zero-coefficient terms.
- prepare_recover: for every valid graph and positive g, every
  prepared incidence from the actual place and prepare recovers its
  Boolean variable value under genuine advice when the two linearPart
  polynomials are evaluated at one. All block-index, mask, term,
  equal-weight, uniqueness and advice lookup premises are discharged.
- directPrepared: constant zero addresses, one unit coefficient and
  zero marker per incidence. One empty zero-width block preserves
  the existing advice index 0. It costs zero bits.
- direct_support, direct_recover, direct_cluster_bound,
  direct_advice_bits_zero, direct_advice_actual and direct_incidence_origin
  all independently kernel-checked. The direct branch calls the same
  countPrepared algorithm. scheduledRun chooses that branch below the
  graph-independent padding threshold and admittedRun otherwise.
- Four direct counting fixtures and one invalid-graph refusal passed.
  The earlier empty-block-list design panicked at runtime; the final
  zero-width block fixes this. The final replay rejects panic output.

## Remaining boundaries

This qualifies the structural and exact-retrieval portions of the
construction, not the full Theorem 6 or Theorem 1. Need final unified
scheme theorem, advice locality/linearity and codec correspondence for
the actual occupied advice representation, polynomial-time construction
bound, and the coefficient-level count proof. The direct branch is used
only on the parameter-dependent finite region, not as an unbounded
alternative counting algorithm. The uniform schedule and bit-cost bound
must include its actual cost. Neither the returned signed count's
nonnegativity nor universal exact counting is proved here.

Global proof-style CI still reports long lines in earlier stack modules
and must be addressed separately with requalification of changed blobs.
The qualification-only workflow #539 is not merged into the proof stack.
