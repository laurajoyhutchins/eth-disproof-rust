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


## Compact cardinalities and universal rational advice bound

The finite-parameter admission obligation above is now discharged for every
rational delta=p/q with 0 < 2p < q, which is the parameter domain used in
the proof of Theorem 1. The source's RIR address set, hint formula, decoder
and fixed-width bit encoding are unchanged.

| Module | Exact kernel-checked Git blob | SHA-256 |
| --- | --- | --- |
| GirBinomial.lean | 3a509c770cf6aec74185e78ac685b13ce9b14607 | 1044e4493dcac92aac82910e1ce13b58f67baa0666b917843cd0468a6e422039 |
| GirAdviceBound.lean | 67b81e1c1b938b6ef8532dfdd602e2e7cf1bfafd | 214a9fdce3e243edc37e047e4c1553ec42264908a659883de597ca831f46d46f |

Local qualification: Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52),
both new modules compiled with lean -o after the previously admitted
modules. Seventeen printed theorem dependencies contain only propext,
Classical.choice, Quot.sound; no sorryAx. Seven new decidable examples
passed. The four imported local modules' Git blob hashes match main.
No Mathlib imports were required. Replay the preceding shell recipe
with GirBinomial and GirAdviceBound appended to the module list.

### Computational contract

- statsRun n j is a tail-position loop performing j consecutive
  coefficient updates, each using exact integer multiplication and
  division. The state contains the current coefficient and inclusive sum
  plus counters, not an address list. statsRun_correct proves correspondence
  to Pascal coefficients and sums; statsRun_bounds bounds both returned
  numbers by 2^n. This is not a native allocator or compiled stack bound.
- databaseSizeRun and adviceSizeRun agree exactly with addresses.length
  and packetLength, respectively. The old list-based budgetOK remains the
  reference. compactBudgetOK_eq proves equality of the new compact
  admission check for all natural parameters. New consumers should call
  compactBudgetOK and use parametersRun, not evaluate the reference check.
  The packet generation/decoding stage itself still enumerates addresses;
  this change removes enumeration from cardinality and parameter admission.
- Exact recurrence: c_0=1, c_(j+1)=c_j*(n-j)/(j+1).
  For admitted d<k, compact admission takes k+d updates, with numbers
  having O(k) coefficient/sum bit widths (the multiplication temporary
  and rational comparisons also require their operand widths). Not a
  formal arbitrary-precision native bit-complexity theorem.

### Universal constructive parameter bound

Let a=floor(log2 q)+1, t=32a, m=qt, k=2qm=64q^2a,
and d=k-floor(pk/q)-1. k is a multiple of q, so the floor is
handled exactly. For j+1+m<=k, the adjacent-coefficient ratio is
at least (q+1)/q. The elementary finite Bernoulli inequality gives
(q+1)^q >= 2q^q; m steps thus give t doublings. Monotonicity up to
the central coefficient gives 2^t*C(2k,d)<=C(2k,k).
The prefix has at most (d+1)*C(2k,d) terms by monotonicity.
budget_polynomial proves q*k*(2k+1)<=2^t using binary-log bounds.
Combining these inequalities proves the exact packet budget and
the distance condition without Chernoff or analytic limits.

- universal_budget proves compactBudgetOK k d p q = true.
- universal_advice_bound connects the same witnesses to budgetOK.
- universal_packet_bound and parameters_packet_bound bound the
  actual encoded packet's bit length.
- parametersRun constructs an admitted parameter record directly;
  parameters_nonempty proves a positive database length, and
  parameters_far gives the source distance inequality for every
  permitted read.

The bound k=O(q^2 log q) is explicit and conservative. For reciprocal
integer tolerances it has the same order as the paper's sufficient
k=O(delta^-2 log(1/delta)). For general rational p/q it is governed
by the denominator, not necessarily by 1/delta alone. A smaller
positive rational tolerance also implies the requested bounds for a
larger real tolerance by monotonicity and rational density, but that
real-valued corollary is not separately formalized in this Lean-core
module. Rational scalar extension/linearity, the full geographic
embedding, and the end-to-end counting/resource theorem remain open.
Do not interpret the guaranteed parameters as practical database sizes.

Actual local Lean evaluator smoke results (not kernel proofs of resource use):
```lean
import GirAdviceBound
open GIR.RobustRetrieval
#eval (universalK 3, universalD 1 3, compactBudgetOK (universalK 3) (universalD 1 3) 1 3)
-- (1152, 767, true)
#eval (universalK 5, universalD 1 5, compactBudgetOK (universalK 5) (universalD 1 5) 1 5)
-- (4800, 3839, true)
#eval (universalK 8, universalD 3 8, compactBudgetOK (universalK 8) (universalD 3 8) 3 8)
-- (16384, 10239, true)
#eval (Nat.log2 (databaseSizeRun 10000)+1, Nat.log2 (adviceSizeRun 10000 8000)+1)
-- (19993, 19428)
```
The four smoke expressions completed together in 4.79 seconds on the
local evaluator; process max RSS 1,607,452 KiB includes Lean itself,
elaboration, imported modules and all four expressions. This is not a
standalone function allocation measurement and does not qualify the
end-to-end RIR decoder or GIR algorithm.

Next: use the guaranteed parameters in the 2-local GIR construction.
Implement explicit linear coefficient operators and the balanced
incidence placement. Address generation and large public key table
access still require resource-conscious implementations.
