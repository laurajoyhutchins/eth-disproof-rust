# Constructive QueryStream static cost audit

Scope: verified main aa074451ae4d03e2874c6856045f0c2ef9268b87; signed integration PR #500 head 48b776ba33b65e0061af2906be0429f40edd33df; independent #502–505 candidates. Upstream openai/math 4eaee87548250b2682affda7d05d947c05554bae. Static source inspection only: no compiled IR, measured allocation trace, new kernel qualification, or end-to-end execution claim.

## P0: streaming and correctness of the cost model

- QueryStreamConstructiveSignatures.codedSubtree (#500): List.ofFn materializes N(depth) child codes (including zeros); codeSum then reduces. N=2^h. Replace with rank cursor + one accumulator per active depth; compare exact decoded result against codedSubtree_decode. Avoid finite-domain forall implementation that allocates all ranks; use explicit bounded predecessor cursor. Reuse AttainedSignatures.rescan_emits_iff and SignatureTupleTraversal.eventTotal_cost_le/retainedFrames_length_le. Count comparisons including rejected candidates.
- QueryStreamConstructiveLeaf.headScan: recursive call before gate/normalization yields a source-level continuation chain of length 2^h, rather than a bounded cursor. Tail-recursive scan with accumulated normalized dictionary. Reuse headScan_correct and Good/length bounds. No compiler elimination presumed.
- QueryStreamConstructiveHash.scanRun: recursive call before scoring has depth visitCount=2^(depth*digitWidth m). Replace with ascending cursor and cached strict argmin; preserve tie order and refusal. History depth is loopCap, not candidate count. #502 massRun visits all m clause indices, including repeats; charge each actual marked callback.
- #504 QueryStreamCodeSearch.firstRun: recursive descent through full candidate bound before testing any rank, even for an immediately successful candidate. Tail cursor, explicit early exit. Also replace any finite forall checker whose implementation materializes domain by streaming rejection latch. Keep complete finite radix coverage and certify actual candidates; use CodeChecks.no_graph_rejection_iff/no_local_rejection_iff.
- #505 QueryStreamHighScheduling.prefixRun: source-level depth 2^|H| before summing. Tail cursor and one natural accumulator; prove rank-prefix equality and use HighQueryLoop.rank_prefix_le. Charge refused calls and keep optional mark distinct.
- QueryStreamConstructiveDFS.runFuel: already a frontier traversal, tail-position call on successful step. Root potential is huge numerically but bit length O(literalMass); do not confuse conservative fuel with actual visit count. Use upstream exists_normalized_finished_visit_bound, pending_length_le_literalMass and actual compiled stack/representation qualification.

These are definite source-level materialization or non-tail recursion hazards, not measured native memory usage. Tail recursion alone does not prove actual peak space; qualify Lean compiler output and retained objects.

## P1: schedule and actual work

For fixed-width k-CNF and original parameter schedule, let f=n-|H|, h_g=head width, A_g=attained key count, T=product A_g, P(f,J)=sum_{j<J} 2^j * choose(f,j). Use upstream DifferencePairs.pairCount_eq_sum/calls_le. For J>f, P=3^f; even J=Theta(f) yields exponential growth. Sufficient asymptotic condition J=o(f) for subexponential pair count (entropy bound), stronger than necessary crude J log f=o(f). No claim that the current constructors realize this condition.

At one prepared node, bound traversal by P(f,J) times [O(r*T*4^hmax*K) + T*L + polynomial array arithmetic], where K bounds one candidate/predecessor key operation and L bounds one numerical leaf including all head rescans and all factor arithmetic. This is a schematic composition, not a measured or proved bound. Upstream SignatureTupleTraversal.eventTotal_cost_le supplies the event-count inequality, and AttainedSignatures.card_integer_representative_le_rank supplies A_g <= (2*h_g*W+1)^rank(A_g matrix). Bound actual produced row magnitudes and ranks; do not replace T by a full assignment count or multiply independent exponential factors without checking their exponents. Include all Q nodes, high ranks, marked candidate scores, sparse-code search, and actual outer DFS leaves. Prove every multiplier subexponential with uniform parameter bounds. Use existing upstream cost/guard assembly lemmas (CostAssemblyTrialGuards, CostAssemblySelectedGuards, CostAssemblyProducedGuards) rather than invent a new schedule.

- LeafParametersProgram.produce: J=width*R*(2*factors+3*(t-1)+1)/Q+1, t=ambient+Nat.size clauses+1, d=Nat.size Q+1. Guard must hold for every sufficiently large admitted trial, not just selected rows. Explicitly justify exhaustive fallback region or refusal; no blanket subexponential claim for unrestricted guard failures.
- QueryStreamConstructivePacking.typesRun: materializes r^(2Q) types for depth 1. This is not intrinsically exponential in input: sparse guard implies N^2<=incidences (positive factors), so N is polynomial when incidence count is polynomial. Audit actual allocation and packing selection, including intermediate type/word construction; do not remove required universal type semantics.
- QueryStreamConstructiveRing.prepareRun: irreducible search is exponential in extension degree d, which is logarithmic in Q. Thus bounded exponential in d can be polynomial in Q. Verify actual algorithm, scalar width O(t), and avoid enumeration of all 3^t scalar elements.
- QueryStreamConstructiveLeaf.sourceRowCodeRun, coefficientRowRun, pairedCoefficientRows: each incidence reconstructs owner-fiber list/packed polynomial then coefficients across ambient owners. Repeated list membership, idxOf, polynomial compile, read, and table generation. Hoist immutable node/source preparation and precompute indexed owner/plan lookup only if polynomial size is proven. Charge key recomputation through matrixRun/literalNat. Preserve exact integer key, no lossy hash.
- QueryStreamConstructiveLeaf.truncProgram/convolution: dense bivariate truncated multiplication costs O(t^2*J^2) ring multiplications at the coefficient-operation level (assuming indexed access); List.Vector.get and actual ring operations add costs. Sparse dictionaries have qualified u*J bound under Good, not automatically linear-time normalization/product. Count zero entries, duplicates, intermediate work, lookups and allocation. Use fixed-width ring bit cost, not unit-cost arbitrary integers.
- QueryStreamConstructiveRecovery.orderedJets: a callback returning List.ofFn per access, so no guarantee each expensive node is evaluated once. Materialize a bounded Q-by-J table of codes once, after guard; prove lookup equivalence to generated jets and count construction exactly once. Inspect CRT callback accesses; repeated accesses are a potential overhead, not yet measured. Upstream Reconstruction.run_length bounds output coefficients, not peak intermediate storage.
- #500 signedCode negates once per false bit; parity accumulation then single negation is safe candidate optimization with an equivalence proof. DifferencePairs.fold already streams support words; do not replace by words/list or all supports.

## Qualification checklist

1. For each loop: executable cursor invariant, exact visit count or bound, value preservation, refusal preservation, peak retained representation and recursion bound.
2. Instrument actual execution with counters for code candidates/check words, high ranks, pair visits, tuple candidate/duplicate tests and leaves, accepted head candidates, row compiles, dictionary insert/product operations, coefficient multiplies, node evaluations and allocated/retained sizes. Count losing work too. Counters must refine actual code; a separate mathematical counter is not evidence.
3. Use small synthetic tests to exercise huge-domain loop shape without attempting unrealistic full CNFs. Include early success/refusal, empty high set/head, J=1, J>f, distinct and colliding keys. Compare counts and memory scaling with independent reference runs. No extrapolation of small fixtures to ETH.
4. Reuse original fixed-k asymptotic inequalities, establish finite implementation cost refinement (bit widths, operations and compiled representation), then compose on the same terminating run. Keep correctness, totality, time and space gates distinct.

Priority order: cursor refactors and exact per-stage counters; node table and immutable source preparation; parameter-bound composition; compiled retained-space and bit-cost qualification. No active proof or workflow modified by this audit.


## Exact-revision proof-obligation ledger (2026-12-06, iteration after #513)

Historical audit above is preserved. Main after independently qualified merges:
`22f69a83158558c1ce6b9fa05cf7537ac50ea671`. All earlier candidate
dependencies were pinned to `aa074451ae4d03e2874c6856045f0c2ef9268b87`,
OpenAI mathematical source `4eaee87548250b2682affda7d05d947c05554bae`,
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, Lean 4.34.1.

Run [47693640298](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47693640298)
checked the exact five manifest blobs after restoring and revalidating cached
upstream dependencies. It reported three KERNEL_CHECKED and two NOT_QUALIFIED.
The three passed modules were merged individually, not the aggregate branch.

| Obligation | Candidate revision / evidence | State and remaining premise |
|---|---|---|
| Initial rows and marked score collection | #502 `90804706b683798cf7d285b72e0c865e143518e8`, merge `b5ee167c78666d13652d329fd75159763765f0e7` | Kernel checked and merged; good-code input and exact marked callback still required |
| Outer automatic DFS and counting | #503 `39b4a6591fe7705e51ab0a752af490313badc1e3`, merge `c4f4dfc1673ea86f7d8d19d3188e10bb246e0cd7` | Kernel checked and merged; terminal callback completeness and admissible M still required |
| High-rank scheduling | #505 `1c13729529e5c32c057cef00cc273fc412fd8f20`, merge `22f69a83158558c1ce6b9fa05cf7537ac50ea671` | Kernel checked and merged; residual callback equality still required |
| Frontend admission | #501 `0e75fad9177d7021148e51c5b468872cef9ecc6f` | Candidate repair to reduce let before split; successful admission preservation is not all-input admission completeness |
| Finite code search | #504 `ed5ace292e3ee9b25b3cc1a7b862ffb092d0e834` | Candidate repair replaces dependent match with explicit final candidate check; charge this check; resource and tail-cursor proof still open |
| Signed contraction | #500 `c1305913aa3964c913d972736984030bc1478fef` | Candidate typed composition repair for previous whnf timeout at line 56; no heartbeat increase |
| Traversal and streaming | #508, #509, #512 | Pending independent qualification, substitution in actual numerical path and lifetime bounds |
| Coefficient arithmetic | #513 `27f8cef2628928e8f7d6a1956eb98e5e7fef29c4` | Exact triangular scalar-call count proof candidates; original receipt projection, internal bit costs and integration pending |
| Cache construction and access | #511, #514 `5a5eddc8c81cfad24cf5b24aea4a44c29619b6e1` | Candidate lookup comparison and hit/miss receipts; producer, key comparison, construction, lifetime and allocation bounds pending |
| Node evaluation | #510, #515 `5fd3e9a2638d8b9cbec6da2a5c686361441e5547` | Candidate stored-jet receipt aggregation; evaluator receipt soundness, refusal handling, recovery cost and physical invocation counts pending |
| Uniform time and space | #507 audit | Open; prove complete executable parameter schedule and actual bit widths, traversal cardinalities, preparation and allocation costs |
| Native refinement | Existing compiler/runtime stack | Open; qualify actual IR, Rust representation and arbitrary-precision operations, including resource model |
| Combined theorem / ETH consequence | No final declaration | Open; same executable must have unconditional correctness, totality, cost and refinement |

The admitted theorem axiom printouts used only standard Lean foundational
axioms (propext, Classical.choice, Quot.sound). No new proof of absence of
noncomputable executable transitive dependencies is claimed.

Qualification-only PR #506 revision `57c09f9e47a8406c154e5f13f36b34000267e16f`
repins #501/#504. Run 47703104123 was in progress at this iteration.
Signed revision run 47703143418 was in progress.
Qualification-only PR #516 revision `580333177e6a918ef267d71d06f8295bd87582df`
pins eight cost candidates (#508–515) and four local source dependency blobs.
Run 47703578844 was in progress. These are not pass receipts.

### Explicit complexity gates

For f free coordinates and retained precision J, the original bounded pair
family has P(f,J) = sum_{j=0}^{min(f,J-1)} 2^j binom(f,j) for J > 0,
and P(f,J) = 0 for J = 0. For J > f this is 3^f. A uniform
subexponential result requires a proof that the actual selected schedule
controls pair cardinality along with the other factors; scalar multiplication
metering cannot establish this. The exact fixed-width upstream cost
inequalities must be connected to constructive parameter and leaf admission.
The arbitrary-width CNF domain requires an independent width/encoding or
sparsification argument: a fixed-k theorem alone is insufficient for a
uniform all-CNF bound in the original variable count.

The local container had neither Lean nor Lake and could not reach GitHub.
This iteration used exact-source GitHub checks and retained upstream cache
receipts; it did not perform a fresh independent upstream build or a native
bit-cost benchmark.
