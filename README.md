# OpenAI ETH construction: Rust implementation study

This repository studies the counting machine defined in [OpenAI's Lean ETH construction](https://github.com/openai/math/blob/main/lean/docs/378.md). The implementation preserves source identities, compiles supported operations to Rust, and uses independent Lean execution to check correspondence where available. Performance work is evaluated against the total counting cost.

**Current boundary:** the source-defined frontend and selected machine fragments run. A complete general nonterminal #SAT count and its primitive-machine complexity bound are not yet established on `main`.

## Current proof attempt: Geographic Information Retrieval (GIR)

The active mathematical route follows Noam Mazor and Rafael Pass, [*Counting from Geographic Information Retrieval: An Elementary Refutation of ETH*](https://eccc.weizmann.ac.il/report/2026/347/) (ECCC TR26-347, November 25, 2026). It is an independent counting construction that reuses verified components of the earlier OpenAI/Anthropic work where their contracts match; it is not a claim that the original QueryStream program has already been faithfully executed.

**Target.** Construct one total, executable exact counter for sparse 3-CNF, prove its count equals the number of satisfying assignments, and establish a uniform worst-case subexponential bit-operation bound in the number of variables. Transfer to general 3-CNF through disjoint counting sparsification. General finite CNF exactness and Lean-to-Rust refinement are separate obligations. An ETH refutation requires the correctness and time bound for the **same** uniform algorithm, not just a finite-parameter identity or an abstract arithmetic-operation count.

### Proof outline

1. **Robust information retrieval (Theorem 8).** Encode database slots by weight-`k` binary words of length `2k`. Store low-order subset-sum hints; reconstruct a target bit using signed inclusion-exclusion and only sufficiently distant reads. For rational tolerance `p/q` with `0 < 2p < q`, construct `k = 64 q² (floor(log₂ q) + 1)` and `d = k - floor(pk/q) - 1`. Prove the actual packet length and read-distance guarantees using compact exact binomial arithmetic.
2. **Geographic embedding (Theorem 6).** Color variable clusters cyclically and balance predicate clusters by neighbor-color type. Rank incidences within each endpoint-color pair, pack them into RIR copies, and swap coordinates to obtain compatible two-local addresses. Bound peak load, copy capacity, unused-slot overhead, total advice size and the support of each nonzero retrieval coefficient.
3. **Bounded-degree reduction.** Replace each variable occurrence by a distinct copy, joined by a directed implication cycle enforcing equality. Prove a bijection between satisfying assignments on used variables and reduced assignments; restore the factor `2^unused` for unused ambient variables. Account for the size of the reduced instance and its effect on the parameter schedule.
4. **Geographic counting (Theorem 1, Section 4).** Express retrieval by linear coefficient operators, mark distant incidences with formal variables, and split each advice packet into local contributions. Enumerate compatible full/partial advice vectors and low-degree incidence masks. Sum over each cluster's local assignments, then multiply the sparse integer polynomials. Prove the coefficientwise identity with the marked reference polynomial, including the advice-fibre split and all signed contributions.
5. **Unique coefficient ownership and reconstruction.** Assign each monomial to its first low-degree axis, prove coverage and disjointness, and sum the owned coefficients with the required signs. Establish that the result is exactly the nonnegative satisfying-assignment count. The existing scalar contraction identity at all markers equal to one is useful but does not replace coefficientwise correctness.
6. **Uniform complexity and composition.** Construct parameters for all input sizes (including the small-instance boundary). Bound the number of advice candidates, masks, clusters, local assignments and polynomial operations; charge actual integer widths, allocation, indexing, packet construction, and bit operations. Compose the proved leaf with the existing disjoint sparsification driver, then qualify the same executable computation and its Rust realization.

### Qualification snapshot (December 6, 2026, Mountain Time)

| Component | Status and evidence |
| --- | --- |
| Finite RIR decoder, restricted reads and actual packet codec | **Merged, locally kernel-checked**: [#528](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/528). |
| Compact binomial arithmetic and constructive rational advice parameters | **Merged, locally kernel-checked**: [#530](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/530). See [replay and exact source hashes](eth/docs/gir-robust-retrieval.md). |
| Executable geographic leaf, integer retrieval operators, occurrence reduction and scalar contraction | **Open implementation PR**, locally checked modules and bounded differential fixtures: [#531](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/531). Full counting identity is not proved. |
| Balanced placement, incidence load, capacity, global advice and prepared-term support | **Open stacked proof PRs**: [#533](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/533), [#534](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/534), [#535](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/535), [#536](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/536). Their receipts report local kernel checks without `sorryAx`. The final theorem `universal_prepared_admission` establishes all four actual structural gates (`placementOK`, `balanceOK`, `globalBudgetOK`, `supportOK`) for valid bounded-degree graphs above the graph-independent threshold, under the specified rational schedule. It does not establish exact retrieval or counting. |
| Shared disjoint sparsification and scalar contraction adapter | **Open, conditional and not kernel-qualified**: [#532](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/532). Pinned Mathlib import closure and leaf soundness/totality remain required. |
| Complete theorem dependency graph | **Draft**: [#529](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/529). The [proof contract](https://github.com/laurajoyhutchins/eth-disproof-rust/blob/79b932c1ae9151bfa40027117107dbec1fe52965/eth/docs/gir-proof-obligations.md) contains candidate statements and intentional unproved obligations; nine parameter adapter theorems have since been locally checked. It is not a production import root. |

**Remaining critical path:** complete the occurrence-copy bijection and overhead, exact prepared retrieval and the full two-local scheme, coefficient-level contraction and ownership, and all-input admission (including small instances). Then discharge uniform loop/bit-cost and composition obligations and qualify the executable Rust refinement. The current guaranteed RIR parameters are extremely conservative; the prototype's explicit address and hint generation must be charged or replaced with qualified resource-conscious implementations. No exponential reference oracle is part of the proposed fast leaf.

The active proof stack is not yet merged as a whole. Local kernel checks apply to the exact source revisions in the corresponding receipts; successful fixtures are not proofs of universal correctness or runtime. **ETH has not been refuted by this repository.**

## Build and run

The Rust toolchain is pinned to **1.99.1**. From the repository root:

```sh
cargo test --locked --offline --all-targets

# Execute the source-defined frontend (not a #SAT counter).
printf 'p cnf 3 3\n1 0\n1 2 0\n-2 3 0\n' | \
  cargo run --quiet --locked --offline -p lean-eth-reference --bin eth-frontend
```

That frontend runs `Native.frontendCommand` as a physical register-and-stack machine and reports instruction and occupied-stack-bit counts. It does not report the number of satisfying assignments.

To check a small answer with the **separate exponential oracle**:

```sh
printf 'p cnf 3 2\n1 2 0\n1 3 0\n' | \
  cargo run --quiet --locked --offline -p lean-eth-reference --bin lean-eth-reference
```

The formula has **5** satisfying assignments. The oracle uses bounded enumeration and is separate from the proposed algorithm.

For executable boundaries, see [the evidence](eth/docs/evidence.md), [missing source stages](eth/docs/remaining-lean-port.md) and the [frontend interface](eth/docs/m2-runnable-frontend.md).

## Repository layout

The [directory map](docs/repository-layout.md) separates the generic `compiler/`, the ETH-specific `eth/` crate, and optional `experiments/`. These are distinct acceptance gates and are deliberately not one Cargo workspace.

## Lean compiler IR to Rust

This is a separate G1 compiler project within the repository, not a replacement Lean parser or proof kernel. Lean 4.34.1 remains responsible for parsing, elaboration, ownership lowering and executable compiler IR. The [canonical native backend](compiler/README.md) reads that IR in process and emits Rust for a bounded supported subset. The current generated code embeds a Rust value runtime; it has not established complete physical reference-count equivalence with Lean.

The next step is to execute generated Rust against **Lean's existing C runtime through an audited adapter**, compare output and ownership traces, and only then replace individual runtime operations with native Rust equivalents. No C-backed generated execution adapter is claimed complete today. An independent Rust proof kernel belongs to a separate project. The Lungo experiment is not the production code generator.

Build the independent CLI with `cargo test --locked --offline --manifest-path compiler/cli/Cargo.toml -p lean-compiler-cli`.
The `lean-rust-compiler` binary lives in `compiler/cli`; the ETH crate retains only a thin legacy entry point and contract re-export. No ETH algorithm is loaded by the compiler.

Read the [architecture](compiler/docs/backend-first-architecture.md), [current status](compiler/docs/compiler-status.md), [runtime contract](compiler/docs/execution-runtime-contract.md) and [compiler CLI](eth/docs/compiler-ir-backend.md). The ETH-specific noncomputable QueryStream source still has its own G2 executable-correspondence obligation.

## Mathematical research

- [The 2-adic recursion](research/two-adic-recursion.md): packets, weighted modes, group contraction and the Lean theorem still needed.
- [Spectral group actions](research/spectral-group-actions.md): pair swaps, Krawtchouk structure and what compression must preserve.
- [The cost of the complete algorithm](eth/docs/worst-case-and-polynomial-overhead.md): the enormous parameter regime, precision, packet work, interpolation and leaf sizes.
- [Lean-to-Rust correspondence](research/lean-rust-acceptance.md): why a compiler-IR backend alone cannot execute a noncomputable source declaration.
- [Research record](research/README.md) and [literature](research/literature.md).

## Documentation

The [MkDocs site](docs/index.md) renders the existing Markdown with navigation, search, and equations.

```sh
python3 -m pip install -r docs/requirements.txt
python3 -m mkdocs serve
# Check the generated site:
python3 -m mkdocs build --strict
```

The documentation workflow builds a static-site artifact. A public GitHub Pages URL is not implied by that build.

## Source and provenance

The [manifest](eth/reference/source-manifest.json) pins `openai/math@4eaee87548250b2682affda7d05d947c05554bae`. The canonical Cargo workspace lives at the repository root; the implementation crate is `eth`. [Source and tests](eth/README.md), [contributing rules](CONTRIBUTING.md), and [the historical port record](eth/docs/reading-the-history.md) document the implementation history.

Earlier Python/Cython Sudoku experiments remain on the [historical research branch](https://github.com/laurajoyhutchins/eth-disproof-rust/tree/python/sudoku-research). They are not the active Rust counter.

This is independent research, not an official OpenAI release. Original work is [MIT](LICENSE); upstream adaptations and notices are documented in [Apache-2.0](LICENSE-APACHE) and [NOTICE](NOTICE).
