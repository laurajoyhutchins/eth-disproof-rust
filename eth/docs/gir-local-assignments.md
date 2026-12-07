# Local assignment coordinates and factor congruence

Independent [run 47841746607](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47841746607),
job 146706916099, succeeded at exact source head f2ff21d44025c8554382277538b7674b17224431.
GirLocalAssignments.lean Git blob 11c300eabbafb09ba5ff4a9a7d4da8ff2ef8a5ee.
Pinned Lean 4.34.1 core-only replay: 25 modules, 203 printed axiom checks,
11 new checks, only standard foundational axioms. No sorryAx or panics.

## Established

The exact local lookup used by clusterSum is readBits. It returns false
on missing keys, reads mapped assignments correctly on members, and
roundtrips arbitrary words of matching length over distinct keys.
clusterVars is exactly the filtered variable index list. Its members
are characterized by the index bound and color equality, and it is
duplicate-free. splitAssignment_mem establishes legal local words.
join_split recovers every in-range global assignment coordinate;
split_join recovers every legal local word, including empty clusters.
These are inverse laws on finite coordinates, not yet a proof of a
permutation of the two enumerator lists.

linearPart_congr proves exact polynomial-list equality when assignments
agree on every retained term. linearPart_local and linearPart_remote
derive reader- and target-cluster dependence from explicit faithful
marker-coordinate and two-color hypotheses. clausePart_congr proves
exact equality under equality of the relevant local linear factors.
These are stronger than coefficient equivalence. The premises need
to be discharged for scheduledPrepared, with actual finite index bounds.

## Remaining

Explicit enumeration bijection/multiplicity, finite-range address and
marker-coordinate adapter for both size branches, locality of the actual
split-side advice checks, advice-fibre enumeration, remote selections,
owner completeness and final count. No change to countPrepared and no
new execution algorithm. Earlier failed runs superseded at the exact
qualified blob only. Keep stacked pending integration.
