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
| RIR combinatorics | Thm 8 | weight_layer_length_eq_choose, addresses_length_eq_central_choose, hintKeys_length_eq_choosePrefix, two_pow_le_width_mul_central_choose |
| RIR parameter selection | Thm 8 | relativeDistanceCutoff_lt_and_distance_bound, advice_bit_budget_eventually, compactBudgetOK_eq_budgetOK, exists_admitted_retrieval_parameters, findAdmittedHalfWidth_sound, findAdmittedHalfWidth_complete; implement a computable sufficient search bound |
| Linear operators | Def 7, Thm 8 | hintAt_add, hintAt_mul, decodeTable_add, decodeTable_mul; explicit integer coefficients and rational scalar extension |
| Address placement | Thm 6 | edges_length_le_three_mul_variables, exists_balanced_placement_builder; implement cyclic assignment and reader-type bucketing |
| Embedding | Thm 6 | exists_unique_compatible_copy_colors, exists_capacity_bounded_embedding_builder, slotValue_locate_eq_assignment, slotValue_nonneg_le_one_of_binary; implement exact capacity, injection, padding, and zero-fill |
| GIR locality | Def 5 | reader_variable_distance_le_of_distant_slots, variable_color_eq_reader_or_target_of_same_copy; construct actual scheme from the RIR tables and decoder; prove both advice and decoder support |
| Advice budget | Thm 6 | total_advice_bits_le_budget_of_copy_capacity, exists_two_local_GIR_builder; finite small-instance branch, explicit constants, actual advice codec |
| Weighted count | Sec 4.1–4.3 | sum_advice_fibre_counts_eq_referenceCount, exists_supported_multilinear_predicate_factors, restrict_and_restrictOther_binary, hint_eq_restrict_add_restrictOther, indicator_add_eq_sum_product_indicators, hint_restrictOther_local_of_two_cluster_support |
| Marking and splitting | Sec 4.2, 4.4 | markedInput_one_eq_decode, markedInput_eq_local_add_marked_remote, localInput_depends_on_reader_cluster, remoteInput_depends_on_target_cluster; implement incidence-subset expansion (Claim 2, Fact 3) and actual marked polynomial |
| Cluster contraction | Sec 4.5 | sum_assignment_products_eq_product_cluster_sums; construct local factors and finite local assignment cursors; show truncationCorrect |
| Ownership | Sec 4.5 | exists_coordinate_le_of_totalDegree_lt, coordinate_le_of_owner_eq_some, exists_owner_of_coordinate_le, owned_coeff_eq_marked_coeff, run_eq_referenceCount_of_pipeline_contracts; canonical coefficient accumulation |
| Cost | Sec 4.6, Remark 9 | lowSubsets_mono, monomial_box_size_eq_pow, adviceCandidates_length_le_pow_bits, partialCandidates_length_le_pow_bits, exists_fixed_parameters_for_exponential_rate_bound; prove actual loop counts, bit widths and integer-operation charges |
| Reduction | Lemma 10 | assignment_constant_of_cyclic_implications, exists_count_preserving_occurrence_reduction; implement occurrence indexing, implication cycles, unused-variable multiplier |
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
