# GIR: robust information retrieval, first executable qualification

Source: Noam Mazor and Rafael Pass, *Counting from Geographic Information
Retrieval: An Elementary Refutation of ETH*, ECCC TR26-347 (25 November 2026),
Definition 7 and Theorem 8, pp. 12-13:
https://eccc.weizmann.ac.il/report/2026/347/.

## Scope

Keep the existing OpenAI and Anthropic formalizations. This is the first
independent GIR layer, not a replacement for their proofs. The runtime
implements the paper's equal-cardinality binary addresses, disjoint-set
hint sums, and signed subset decoder. The restricted read function accepts
a proof of the directed-distance cutoff; the decoder has no full-database
value callback. Its public address list can be inspected independently of
values. The integer-linear table stage works with arbitrary signed integer
values; the bit packet stage is only certified for binary data.

Existing work reused directly: QueryStreamFixedBlocks, exact main blob
b8ecb246bac92b802aaa86ab9f36b02057572aea (PR #527), which packs and parses the
actual advice bytes. The new signed subset fold is specialized to the GIR
formula and does not import the source-specific OpenAI pair traversal.
No duplicate core codec and no new classical data constructor.

| Module | Locally checked Git blob | SHA-256 |
| --- | --- | --- |
| GirRobustRetrieval.lean | 5c33585d8226376bf313b459d7bd995be8bc9d30 | 93346d2a2d6176f0acdd72770092ae8b63a4c296de2c95a16c23d282925688af |
| GirRobustRetrievalTable.lean | 4777d86ce287ec03da674e22db946a2b2348cad7 | 47b4fa063f4754b9d12a65c845857d0b87f41d9511fc4dbabec6022005be0511 |
| GirRobustRetrievalPacket.lean | 5448cccedd54e9921559fee42fd573fd236b705b | d88b2a0bfbfeb3533a71c6cb7875f0f6c95bb15e5f655e57c247900534331626 |

## Qualification

Locally compiled all four modules with lean -o using restored Lean 4.34.1,
commit 5045d0056413266e57c625dcd7c365b10e377c52. All 15 printed
new theorem dependency checks exclude sorryAx and use at most the standard
Lean axioms propext, Classical.choice, Quot.sound. Ten new decidable
fixtures passed (six table, four packet), plus the five original codec
fixtures. A Mathlib cache import failed on a missing native symbol, so
the three new modules use only Lean core and the existing codec.

Replay from repository root with the pinned Lean on PATH:

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd eth/proofs
export LEAN_PATH="$out"
for mod in QueryStreamFixedBlocks GirRobustRetrieval GirRobustRetrievalTable GirRobustRetrievalPacket; do
  lean -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" 2>&1 || {
    cat "$out/$mod.log"; exit 1;
  }
  cat "$out/$mod.log"
  if grep -q sorryAx "$out/$mod.log"; then exit 1; fi
done
```

## Exact guarantees

- cancellation: the signed subset sum cancels every address not containing
  the target, and equal-weight addresses leave exactly the target.
- locality_distance: an omitted high-order hint can be reconstructed only
  from addresses at Hamming distance at least 2(d+1).
- mem_addresses / addresses_nodup: the enumerated database has all and only
  the length-2k weight-k words, with no duplicates.
- decodeTable_correct: actual generated advice table and a truthful
  restricted accessor recover every database entry exactly.
- encodeAdvice_length / decodeAdvice_encode / decodePacket_correct: actual
  binary packet has precisely the declared width, parses into the original
  table, and recovers the entry.
- decodeAdvice_none_iff: rejects truncated and trailing packets. Correct
  length is not authentication or a claim that arbitrary advice is valid.
- budgetOK_spec / budget_far: for a positive admitted rational p/q, the
  actual bit count satisfies q*bits <= p*L and the actual read cutoff
  satisfies q*Hamming >= (q-p)*2k. The admission checker is executable
  but currently computes cardinalities by materializing lists.

## Remaining obligations

This is a finite-parameter realization of the RIR identity and its
locality, not the whole existential or asymptotic Theorem 8. No claim is
made that any small fixture meets its compression target. Prove exact
binomial cardinalities and a compact admission checker before searching
for parameter witnesses. Then prove the Chernoff/advice-size bound and
construct an admitted k,d for every rational delta in (0,1/2), including
the paper's floor convention. Establish explicit linear coefficient
operators (including rational scalar extension) and the 2-local GIR
embedding of Theorem 6. The current word enumeration materializes 2^(2k)
masks and the public-key lookup is linear; the final resource proof must
charge these operations or qualify improved implementations. No full GIR
countSAT, end-to-end resource bound, or Rust refinement is claimed.
