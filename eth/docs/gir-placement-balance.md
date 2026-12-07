# GIR placement balance qualification

This module discharges the foundational cyclic-placement and reader-type
balance bounds for the actual implementation in #531. It does not create
an alternative placement algorithm.

## Exact verification

- Base #531 head: `410e83f11679a6c0c7f50865ac7398ad5e8e62ea`.
- Imported GirEmbedding.lean Git blob: `870fbe34fcb416f30940d35042af1ad8bd5a1161`.
- GirPlacementBalance.lean Git blob: `940635f0be00348bcfbda83110c027a4151f93c7`.
- SHA-256: `b5e33b48de298d7ee30b03c7c182f3cb76d4d3e8ad97c22b2b9de5560c58924d`.
- Lean 4.34.1, using the restored Lean-core-only GIR import closure.
- Successful lean -o; 13 printed dependency checks, standard foundational
  axioms only; two decidable fixtures and one actual predColors evaluator
  fixture. The latter returns [[0,0],[1,0],[0,0],[0,1],[1,1],[0,0]].

Replay the #531 core recipe and append GirPlacementBalance to the module
list after GirEmbedding (no Mathlib or upstream OpenAI import required).

## Established obligations

- digits_length, digits_bounded, digits_get, digits_injective: width,
  coordinate range, digit semantics and injectivity on one full period.
- coordinate_period_count and variable_cluster_bound: every coordinate
  cluster has size at most floor(n/g)+g^u.
- place_cluster_bound: the exact final Boolean cluster-cap conjunct of
  placementOK is always true when g>0.
- count_rank: the actual zipIdx/take/countP ranks for each selected type
  enumerate precisely the consecutive range of its population, as
  witnessed by equality of counts for arbitrary Boolean rank predicates.
- pred_type_count, pred_type_address_bound and pred_type_scaled_bound:
  with K=g^u, type population N_T, and reader address w, the assigned
  population N_(T,w) satisfies N_(T,w)<=floor(N_T/K)+1, hence
  K*N_(T,w)<=N_T+K.

## Next obligation (not yet discharged)

Weight the type-load bound by the multiplicity of each neighboring
variable address in the type, sum over distinct occurring reader types,
and connect that count to actual incidence pairs in place. Then apply
the variable degree bound and fullAddress_count_bound. Prove distinct
rank allocation and copy capacity, bound partially occupied copies,
and discharge universal globalBudgetOK. The current theorem does not
prove the combined balanceOK, all of placementOK, globalBudgetOK, or
the final 2-local scheme existence theorem. In #529, these results
replace the corresponding variable-cluster subobligation and supply
the reader-type component of the pair-load proof; the draft contract
adapter is not yet kernel-checked.
