# GIR incidence-pair load qualification

Stacked on #533 (head 186681300c6ae829afac8032f5eaddd945a5996d); uses the actual place, predColors,
edges, pairOf and balanceOK definitions. No runtime change.

GirIncidenceBalance.lean: exact Git blob
a710af8eb44c60cc5008f7d7a0f36ddf8d6105e4, SHA-256
a3c4ec85c0d470a5da18e9f7b16eb4603f3d7d9a51d708645b0919db55b3fb67.
Locally compiled with Lean 4.34.1 using the same core-only closure
as #533. All twelve printed theorem dependency checks contain only
propext, Classical.choice, Quot.sound or subsets thereof. One decidable
fixture and one evaluator balanceOK fixture (true) passed.
Replay the #533 module sequence, then lean -o "$out/GirIncidenceBalance.olean"
GirIncidenceBalance.lean with LEAN_PATH pointing to that output directory.

weighted_partition and weighted_type_bound handle distinct types and
their multiplicities. pred_type_multiplicity uses the permutation of
mergeSort, not a set of neighboring addresses. indexed_pair_load_bound
sums the per-type rank bounds. edge_pair_count and edge_color_count
identify the indexed sums with actual incidence counts. count_full_periods
and fullAddress_count_ceil remove excess rounding slack on complete
periods. edge_color_degree_bound aggregates the actual degree-three
constraint. place_edges proves conservation of the complete ordered
incidence list. place_peak_bound proves the exact first conjunct of
balanceOK for every validGraph and g>0:
K*peak <= 3*ceil(n/K)+3*K*types, with K=g^(2*k).

Outstanding: second conjunct (copy capacity), full placementOK
including collision freedom and label compatibility, uniform bound on
occurring type count, global padding budget, small-instance policy and
the final Theorem 6 scheme. No claim of full admission or counting.
