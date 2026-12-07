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


## Qualification continuation (2026-12-06, after toolchain restoration)

The preceding ledger is historical. New exact-revision evidence:

- [Independent run 47703104123](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47703104123), aggregate head `57c09f9e47a8406c154e5f13f36b34000267e16f`, reported KERNEL_CHECKED for all five candidates; #501 head `0e75fad9177d7021148e51c5b468872cef9ecc6f`, merge `6eb0e22deb34f1f38aeebd368e7115d6e98bcc4e`; #504 head `ed5ace292e3ee9b25b3cc1a7b862ffb092d0e834`, merge `6489616305491b801eec965ccf17fd0f709de0b3`.
- [Signed run 47714587161](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47714587161), head `54b816fc4456786281eeec5bb29fad0de21b6a8c`, succeeded after changing finite-sum carrier equality from elaboration-heavy reflexivity to extensional membership. No heartbeat increase. Both producedPairRun_correct and producedSignedRun_correct print only propext, Classical.choice, Quot.sound. #500 merge `7d526a29873119957028f3de406f196fd935d85a`. SourceFacts and precision equality remain premises.
- Cost qualification [run 47703578844](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47703578844) was cancelled during a cold upstream dependency build after 10761/10978 jobs. No cost candidate check ran; no successful cost receipt or complete cache resulted. Avoid repeating that uncheckpointed cold build.
- #517 head `45e5853d491c231b641dcfc30f136f92fb17f6fa`: finite-rank metering and tail-position search adapter. Its standalone QueryStreamFiniteCursor.lean blob `313826084eeae27329f5b09b15ee09ae1e70e5f3`, SHA-256 `45f92b72d445b54bc89371b4670488338cd7130fa32ee7ec38eb774f2fd9af85`, was checked directly with locally restored Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52` using lean and lean -o. Six theorems (scan_append, run_succ, scan_spec, run_bound, run_complete, run_sound) and four decidable examples passed; each theorem prints only propext and Quot.sound. A separate local function-decoder analogue of the three adapter lemmas cursor_eq_firstRun, searchMeteredRun_bound, searchMeteredRun_eq also passed. This analogue is not qualification of the full sparse-code module; the exact adapter still requires its pinned dependencies.
- #518 head `b81ce6e28b28c9cbf4e3e9aca48bf1b67ceb92df`: candidate discharge of the positive-ambient checked admission width and scope premises via actual encoded literal bounds. Sparse dispatch guard, source production and resource bounds remain open.
- #519 head `d680351d93e23a251e17062fee0f0b9d6573c225`: candidate composition of finite code witness construction and hash selection; requires exact marked service, positive m/B; original raw decoder used and initial row correspondence targeted. Trial and final row provenance, residual numerical service and resource accounting remain open.
- Aggregate #506 head `7f895105df35c54439cbf03b6bbf9d61f250f29a` pins #517–519 and the previously qualified independent dependencies. No new Actions run was observed for that exact head at the last inspection; these three adapters remain unqualified.

Local recovery: all 18 available base source/dependency/compiled ZIP archives matched their manifest hashes. Restored 7469 Mathlib .olean objects from the B–Z archives and three incremental A checkpoint groups, versus 8548 expected. Source archive HEAD is the pinned OpenAI commit and the SubexponentialSAT source diff against HEAD was empty. A static header-closure inventory for SparseCodeProgram and QueryPairEvaluation still reaches the umbrella Mathlib import, and finds 1061 missing Mathlib objects and hundreds/thousands of unbuilt OAI objects respectively; it is not a fresh kernel build or an exact native import-parser inventory. Direct git network access remains unavailable. The standalone finite cursor required only Lean core and did not rely on this partial Mathlib cache.

Upstream Final.lean contains exact_count_eth and exact_count_and_sat statements about one fixed primitive machine for each fixed k >= 2; those statements must not be presented as a qualified Rust/native theorem or a uniform all-width CNF result. The pinned full Final.lean dependency closure has not been independently built in this local environment.

Highest-priority remaining gate: actual prepared-source construction supplying the SourceFacts and precision equality to producedSignedRun_correct, then connect jet recovery to the residual marked/unmarked count and the merged high and outer schedulers. The cost proof must qualify the actual integrated program rather than treating a logical receipt count as bit cost.


## Prepared-source continuation

- Identified computational witness choices in pinned upstream PreparedSource.generatedCode (selects a typed idempotent witness from Produced.idempotent) and PreparedSource.cacheWords (selects a fixed-width integer-cache witness). Neither is a permissible executable constructor.
- #521 head `0958e6ce6bbeee8daf752c5f2510fe4c0a023a50`. QueryStreamFixedBlocks.lean exact blob `b8ecb246bac92b802aaa86ab9f36b02057572aea`, SHA-256 `f60049669d49a87c6d5cfe18e0b876b43335c684182272e335ea6862669edf92`: locally kernel-checked with Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52) using lean -o; six universal theorems print only propext and Quot.sound, five decidable fixtures passed. Rejects truncated and trailing data; bidirectional exact fixed-width coefficient-major serialization. The initial style failure was two long proof lines; wrapped and locally rechecked, then matched Git blob. Proof style run 47718769888 passed. QueryStreamProducedBytes.lean blob `c44f63025bb38609cfa1d9dba41d13a25c09d01a` remains a candidate: decode actual idempotent port281 and compute H-cache via original cacheIter/initialCache plus zero padding. Its source-specific theorems have not been kernel-checked.
- #522 head `ac2e6a22bb126b83e48a1412da7b69afe611e273`, stacked on #521: candidate addressed Native.Inputs and ProducedSource construction from guarded query and actual selected first/tail words; construct exact master serialization, source storage cap, owner/plan correspondence and H-cache. Does not claim that synthesized Data is the endpoint of an executed native trace. Proof style run 47718771718 passed; source-specific proofs and compilation unqualified. In particular, verify that the computational projections of the original packing and metadata records can be compiled.
- #506 qualification-only branch had a conflict with merged #501 and #504, explaining why no new pull_request runs appeared. Reconciled against main `e57938e95ffc40df279d5c0178c7607efc66dc90` with a two-parent merge commit `84263f7e2218c82b1a25d474c601b53b4e202024`, preserving exact manifest candidate blobs and unchanged upstream target list/cache key. Confirmed mergeable; style run 47718836408 observed in progress. Do not merge the aggregate qualification branch. No kernel receipt for #517–519 observed yet.
- Remaining critical executable boundary: SourceBank.Parameters.ofInputs uses a mathematical ring unit denom and the noncomputable coordinate encoder represent in its integerWord field. The executable leaf's localSourceRun actually calls integerWord. Implement and prove the constant-vector integer embedding using the existing encoded scalar/constantCode path, separate proof-only ring-unit information from computational parameters, and relate the resulting actual spec to the pinned signed-pair target. Selected packing words, generated ring preparation, exact residual reconstruction, full query service, uniform bit/space bounds, and Rust refinement remain open. Do not equate the locally checked byte decoder with a verified prepared-source factory.


## Integer-coordinate and source runtime continuation

- #524 head `add82862fc201109488b2288f34050cda056ce16`. The exact QueryStreamIntegerCoordinates.lean blob `f79acead662e78c3dcb9e1f27fe3658d3e35c74c`, SHA-256 `6c68b6beded6a2539f065a39e8aab3388a1752d4da9e95148494a17d98471845`, was compiled with lean -o on the restored Lean 4.34.1 compiler (5045d0056413266e57c625dcd7c365b10e377c52) and the pinned Mathlib cache using only Mathlib.Data.ZMod.Basic and Mathlib.Algebra.BigOperators.Ring.Finset. All four universal theorems and four decidable fixtures passed. residue_value, reconstruct and unique_coordinates print propext, Classical.choice and Quot.sound; residue_bound prints propext and Quot.sound. The executable coordinates definition uses the signed ZMod cast at coefficient zero and zero elsewhere, not a quotient inverse or magnitude-length addition loop. The local receipt did not compile the source-specific adapter.
- QueryStreamSourceRuntime.lean blob `91f29995b2b8a5107d257200355f0fdd3fe309d7` is a candidate: use the original encodeWord on explicit integer coordinates, prove exact canonical-byte equality to Parameters.represent, construct a data-only Runtime (including the original encoded denominator inverse, not the mathematical unit), retain the original local/packed/owner row circuits and coefficient materialization. Equality and inherited semantic correctness theorems are pending kernel qualification. This view has not yet been wired into the complete leaf/signed evaluator; it does not establish the executable Factor.Spec producer or total count.
- Independent [qualification run 47718836396](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47718836396) on `84263f7e2218c82b1a25d474c601b53b4e202024` restored the pinned upstream cache and completed candidate compilation. FINITE_CURSOR and #502/#503/#505 were kernel-checked. #518 failed on the dependent map indexing in queryRun_codes_lt; #517 failed only on initialCodeMeteredRun_eq Option composition; #519 was blocked by the failed dependency. Do not infer successful combined preparation.
- Repaired #517 head `98c110b78c88b62c1c10a8b4f178e177e4ca58fb` blob `dc10593342ca04a94a70ccd6d7854bda3150f2c5` and #518 head `4d23117cf0cfcc962075fe17ce9d17244d39710f` blob `dd40a2f7f0434352824f17c26a56f553a87a86b5`. Isolated generic Lean-core analogues of the Option match equations and explicitly typed List.getElem_map equality passed locally; these are not full module receipts. Repinned both in qualification-only #506 head `36f7b06c7b32f372627d92287a6f5f34d73affa1`; no acceptance until its exact kernel results are observed.
- #521/#522 exact prior heads passed Lean style and Rust ETH port workflows, not source-specific kernel checks. Cost qualification #516 remains unqualified. Full offline upstream dependency closure, guarded source/ring production, integration through the factor and residual query service, uniform resource theorem and native refinement remain blockers.


## Qualified preparation and representation kernels

- Exact [independent run 47719792800](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47719792800), head `36f7b06c7b32f372627d92287a6f5f34d73affa1`, returned KERNEL_CHECKED for #517 and #519, as well as FINITE_CURSOR and #502/#503/#505. Merged #517 head `98c110b78c88b62c1c10a8b4f178e177e4ca58fb` as `d5227597ba944febff80cdf171491b079010de17`; #519 head `d680351d93e23a251e17062fee0f0b9d6573c225` as `7744d98cad8a2478cceda117380bd821f092df7f`. hashRun remains conditional on the exact marked-query callback and uses the qualified original initialCodeRun; equivalence to the metered search does not mean the metered version is already selected by hashRun.
- #518 failed only on the dependent source-length transport. Replaced the simplifier with explicit Nat.lt_of_lt_of_eq and clauseWords_length: candidate head `1cf2da7babe86999223577d32a526824f998bf77`, blob `9e346afe0768d845f00ee4fcb53467b2d5f1841b`. Repinned in qualification-only #506 head `3a6cdcea23edebd9762af659ec0ece12927782e1`. No exact repaired kernel receipt yet.
- Promote just the standalone representation modules: QueryStreamFixedBlocks.lean blob `b8ecb246bac92b802aaa86ab9f36b02057572aea` and QueryStreamIntegerCoordinates.lean blob `f79acead662e78c3dcb9e1f27fe3658d3e35c74c`. Both were independently recompiled with lean -o on the restored compiler version 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52, using the existing pinned Mathlib import cache for the second. The exact local Git blob hashes matched the PR blobs. Ten universal theorems and nine decidable fixtures passed across the two modules. All printed dependencies are within propext, Classical.choice, Quot.sound. The adapter modules in #521 and #524 and the addressed factory #522 are explicitly excluded from this promotion.
- #526 head `b771059771f5f76463e3bbece01b27e1e552ca8c`, blob `f463eb55d0f548c74646acbddfed708388e36c83`, stacked on #524: data-only factor runtime, encoded factor factory and original incidence/selected-factor/head/leaf/pair contraction. SourceFacts is reduced in the executable path to a proof of the matrix dimension equality; the remaining semantic facts belong to comparison theorems. Physical-output equivalence is separated into leafRuntime_eq, pairRuntime_eq and signedRuntime_eq before invoking the qualified signed theorem. These adapter proofs have not been kernel-checked. No claim that the actual prepared-source factory now compiles or is universally total.
