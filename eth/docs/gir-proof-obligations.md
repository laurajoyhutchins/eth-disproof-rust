# GIR proof obligations (draft; not qualified)

Source: Mazor–Pass, *Counting from Geographic Information Retrieval: An
Elementary Refutation of ETH*, ECCC TR26-347, 25 November 2026.
https://eccc.weizmann.ac.il/report/2026/347/

Base: merged PR #528, which qualifies the finite-parameter RIR identity,
restricted decoder, and packet codec. This draft imports that code without
modifying it. It is an independent third backend, not a replacement for the
OpenAI or Anthropic source-pinned proof.

The file `eth/proofs/drafts/GirProofObligations.lean` deliberately contains
47 named theorem stubs. It must not be imported by any production proof,
release, executable, or axiom-free qualification target. No declarations
in this draft are claimed to be kernel-checked. A successful Lean
elaboration with sorry warnings would not qualify the result.

## Dependency order

| Stage | Source | Main declarations / completion obligations |
| --- | --- | --- |
| RIR combinatorics | Thm 8 | weight_layer_card, addresses_card, hintKeys_card, central_binomial_lower |
| RIR parameter selection | Thm 8 | paperCutoff_locality, advice_tail_eventually, compactBudgetOK_eq, theorem8_admitted_parameters, searchK_sound, searchK_complete; implement a computable sufficient search bound |
| Linear operators | Def 7, Thm 8 | hintAt_additive, hintAt_homogeneous, decodeTable_additive, decodeTable_homogeneous; explicit integer coefficients and rational scalar extension |
| Address placement | Thm 6 | degree3_edge_bound, deterministic_balancing; implement cyclic assignment and reader-type bucketing |
| Embedding | Thm 6 | unique_copy_colors, deterministic_embedding, slotValue_target, slotValue_binary; implement exact capacity, injection, padding, and zero-fill |
| GIR locality | Def 5 | compatible_far_is_close, compatible_two_local; construct actual scheme from the RIR tables and decoder; prove both advice and decoder support |
| Advice budget | Thm 6 | copy_budget_large, theorem6_two_local_GIR; finite small-instance branch, explicit constants, actual advice codec |
| Weighted count | Sec 4.1–4.3 | advice_fibres_partition, multilinear_truth_table, restriction_binary, hint_split, advice_indicator_convolution, hint_other_cluster_local |
| Marking and splitting | Sec 4.2, 4.4 | markedInput_at_one, markedInput_split, localInput_support, remoteInput_support; implement incidence-subset expansion (Claim 2, Fact 3) and actual marked polynomial |
| Cluster contraction | Sec 4.5 | cluster_factorization; construct local factors and finite local assignment cursors; show truncationCorrect |
| Ownership | Sec 4.5 | low_coordinate_exists, owner_sound, owner_complete, owned_coefficients_exact, counting_correct; canonical coefficient accumulation |
| Cost | Sec 4.6, Remark 9 | lowSubsets_monotone, monomial_box_card, advice_candidates_bound, partial_candidates_bound, fixed_rate_loop_envelope; prove actual loop counts, bit widths and integer-operation charges |
| Reduction | Lemma 10 | implication_cycle_equal, lemma10_occurrence_reduction; implement occurrence indexing, implication cycles, unused-variable multiplier |
| Final integration | Thm 1, Cors 11–12 | instantiate exactCounter and uniformBitBound for one actual program and trace, bridge to existing CNF semantics and disjoint DFS, then qualify Rust refinement |

## Important choices and gaps

- The paper uses real rates; the executable admission boundary uses rational
  p/q and integer inequalities. Prove the rational-to-real implication.
  The cutoff is k - floor(pk/q) - 1, matching the paper.
- Use Pascal rows rather than enumerating 2^(2k) masks for budget admission.
  The actual packet still enumerates masks; account for all construction and
  lookup work. Parameter selection cannot assume a witness obtained by
  classical choice is executable.
- Use strict total-degree < u*(κ+1) with κ=floor(3δN), avoiding an
  invalid rounding assumption. The first eligible coordinate owns a
  coefficient; signed cancellation must happen before any output Nat cast.
- Same-color advice blocks use a zero second restriction rather than
  double-counting the assignment.
- The small-instance GIR budget must be handled separately from the
  asymptotic copy bound. Isolated reader vertices affect input size.
- The paper's reduction counts variables occurring in clauses. Preserve
  the multiplier for explicitly declared but unused variables. For general
  CNF, do not assume an arbitrary 3-CNF transformation is parsimonious.
- The counting pipeline and placement builders are contracts with function
  fields awaiting real implementations. The markedCorrect predicate is
  only an at-one check; add the full coefficientwise source identity and
  the constructive expansion, not a brute-force marked oracle.
- The loop envelope is not a runtime theorem. In particular, constant
  parameter overhead is not constant when parameters vary with input size.
  Prove the uniform schedule, construction cost, advice enumeration without
  enumerating all global assignments, bit lengths, allocation, and the
  actual trace of the same computation. No arbitrary cost callback or
  existential fake meter can certify Theorem 1.
- Corollary 12 is a decision theorem. For an exact general #SAT extension,
  use existing disjoint sparsification (not merely an overlapping OR),
  accounting for input normalization, all leaves, and arithmetic.
- Draft CNF and graph types are local statement scaffolds. Bridge them to
  the existing pinned SAT semantics instead of making a third canonical
  CNF representation.

## Replay (once the pinned Lean environment is restored)

From the repository root, compile the existing RIR modules and codec into
a temporary LEAN_PATH exactly as in eth/docs/gir-robust-retrieval.md, then:

    cd eth/proofs
    lean drafts/GirProofObligations.lean

This is a draft elaboration check only. Replace all sorry bodies with
proofs and move qualified modules into the normal proof directory, run the
pinned kernel checks and axiom audit, and only then connect them to the
production backend.
