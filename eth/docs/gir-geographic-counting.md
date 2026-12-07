# Geographic counting: deterministic incidence placement and finite executable route

Source: Mazor and Pass, ECCC TR26-347 (November 25, 2026),
Theorem 6, Section 4, Section 5.1, and Lemma 10.
https://eccc.weizmann.ac.il/report/2026/347/

## Scope and boundaries

This is a finite-parameter executable prototype of the actual GIR
counting method. Do not treat successful fixtures as a universal counting
or complexity proof. The previous RIR and compact budget modules are
unchanged and reused by the new definitions.

| Exact local source file | Git blob |
| --- | --- |
| GirEmbedding.lean | 870fbe34fcb416f30940d35042af1ad8bd5a1161 |
| GirLinear.lean | 2111a90978cf6e331de9530d458183aeb831ec29 |
| GirGeographicCount.lean | 104d884f9a12c6cc7a3ff8ae82f6cfc0a9ca4e87 |
| GirReduction.lean | 92d839f4375a3c706a8dee0fb195a73d27780d27 |
| GirContraction.lean | b194f656ed2a76e90ec86b049ea08eb78355a896 |
| GirGeographicTests.lean | e49a67ca1b8648296dca1ac4c7279e2f255ce231 |

Restored Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52).
The first five new modules compiled locally with lean -o; the sixth
executed with lean. Seventeen printed theorem axiom checks have only
the standard foundational axioms (propext, Classical.choice, Quot.sound),
and no sorryAx. Two decidable embedding fixtures passed. The new modules
use the previously verified Lean-core dependencies only.

Replay from repository root, with the pinned lean on PATH:

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd eth/proofs
export LEAN_PATH="$out"
for mod in QueryStreamFixedBlocks GirRobustRetrieval GirRobustRetrievalTable GirRobustRetrievalPacket GirBinomial GirAdviceBound GirEmbedding GirLinear GirGeographicCount GirReduction GirContraction; do
  lean -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" 2>&1 || {
    cat "$out/$mod.log"; exit 1;
  }
  cat "$out/$mod.log"
  if grep -q sorryAx "$out/$mod.log"; then exit 1; fi
done
lean GirGeographicTests.lean
```

Focused actual test output:
```
8 bounded-degree differential cases passed
occurrence reduction and unused-variable multiplier passed
nonzero remote coefficient and restricted marker ownership passed
invalid-parameter and invalid-index refusals passed
```

The larger differential suite timed out and is not credited. The
remote fixture uses a hand-placed compatible k=2 copy with two slots;
its nonzero marker degree and actual support admission are checked.
The k=1 smoke inputs alone only use complement-distance reads. Small
test parameters are not claimed to satisfy the asymptotic advice budget.

## Embedding and locality

- Variable colors are cyclic base-g addresses; predicates cycle within
  sorted neighbor-address multisets. Each incidence uses its prefix
  rank among incidences of the same endpoint-color pair. Division by
  the compact database size gives the block and the remainder gives
  the slot rank. The slot is binomial-unranked, and its pair of copy
  labels is computed by coordinatewise swaps. Only occupied copies
  are instantiated (zero-filled copies can be omitted).
- Kernel-checked unrank_length, unrank_weight, unrank_injective,
  swap_involution and swap_local. compatible_far composes the
  existing RIR distance theorem with the geographical distance.
- placementOK checks actual endpoint conservation, widths, colors,
  compatibility and collision freedom, and cluster balance. balanceOK
  checks the peak incidence-pair load and the capacity of the copies.
  globalBudgetOK checks the RIR budget at delta/4 and the actual global
  bit count including partially filled copies; globalBudget_bound
  connects that check to the exact serialized packet length.
- These checks are not yet universally proved to succeed for place.
  In particular the paper's asymptotic padding overhead must be bounded
  and a small-N policy established. No fallback counting oracle is used
  on a refused input.

## Actual counting route

GirLinear.decode_linear and recover_linear derive the integer coefficient
operator from the existing signed decoder. coefficient_zero_near proves
that forbidden near slots have zero coefficient; hint_split proves exact
additive partition of advice, including when the two geographic labels
coincide. Occupied slots alone are used in the decoder, with no hidden
full database. Hint keys are still materialized by the existing generator.

GirGeographicCount uses the explicit coefficients to mark each remote
incidence, splits each advice block by slot bit, enumerates eta and gamma
from ranges of the actual hint coordinates, and enumerates only incidence
masks up to the cutoff. Each cluster sums over its own assignment space;
sparse integer polynomial multiplication combines clusters. The first
low-degree axis owns each monomial. No full formula assignment enumeration
is used by countRun. The separate oracle is called only by tests.
GirContraction verifies insertion, addition, scalar, multiplication and
product at t=(1,...,1), a scalar-contraction refinement. It is not yet
a coefficient-by-coefficient correctness proof of the marker algorithm.

GirReduction implements the occurrence copy and implication-cycle
reduction, and restores a factor 2^unused for unused ambient variables.
path_true is a kernel-checked propagation lemma, not yet the entire
bijection/multiplicity proof.

countRun is a checked finite-parameter service; admittedRun selects the
explicit universal RIR parameters, and additionally checks actual global
advice and degree bounds. This latter path is not qualified by an
end-to-end large execution. The conservative universal parameters and
explicit hint enumeration are prohibitively large for small test cases.
No end-to-end uniform parameter theorem, coefficient ownership proof,
full exactness theorem, polynomial-space theorem, native refinement or
subexponential bit-complexity result is claimed.

## Integration work

Use the existing QueryStreamTotality.countAutoRun as the disjoint
sparsification driver with the GIR leaf service, and transfer the prior
IndependentETH.LivePortFold independent-block identity to the GIR
polynomial coefficients. The shared upstream-import adapter is kept
separate from this locally qualified core because the local Mathlib
native import closure remains incomplete. Its reference count equality
and all-input leaf totality must be proved, not assumed as evidence.

Next obligations: universally prove placement admissibility and the
copy overhead; prove full coefficient semantics, low-degree expansion
and ownership coverage; prove occurrence reduction and transfer the
existing disjoint counting theorem; implement budget-conscious advice
generation/rank traversal and prove the actual resource bounds.

Style-only changes after the first run: split one long proof line and add
a module doc comment to the tests. Rechecked exact local sources; focused
test output above was emitted on the final comment-only test revision.
Shared upstream-import adapter: #532, candidate head
`0a2b170e6c6a7e3d591c9677330b0f59794f8168`.
