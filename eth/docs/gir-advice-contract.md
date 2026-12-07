# GIR integer advice, occupied codec and unified functional scheme

## Qualification

Independent [run 47837870643](https://github.com/laurajoyhutchins/eth-disproof-rust/actions/runs/47837870643),
job 146693452740, exact head 8216784c6a78eee41609e89ca48f973857e309d0: **success**.
Pinned Lean 4.34.1 core-only replay: 22 modules, 172 printed axiom
dependency checks, no unexpected axioms (only propext, Quot.sound,
Classical.choice), no sorryAx or evaluation panic. Proof style run
47837870548 and MkDocs run 47837870545 also succeeded. Rust workflow
not yet qualified at the receipt time. Five earlier modules were
reflowed to satisfy the repository line limit and independently replayed.

| Module | Qualified Git blob |
| --- | --- |
| GirIncidenceBalance | 80f45a2305c574fda3459c690fcd95d6748e68a2 |
| GirPlacementAdmission | 81ab03e43f9b313777380cba0933b9b114557f77 |
| GirPreparedSupport | 3f63f34a40a1d2522128b3222b6a278966e49f8f |
| GirPreparedRetrieval | 00fbea8d5c7b8cbcd369931370c9ae4e4d07a792 |
| GirSmallInstance | e9e983620fd91a31f7003cec58806e363fa1c4b6 |
| GirAdviceContract | 8b1a6de9b24342469d27682809f22093f7552afe |
| GirOccupiedCodec | 4d92ff16973accf4c0691e2c52f63ebc2c4451ef |
| GirUnifiedScheme | b40a8d69660b9ee63796955929dcef402444b522 |
| GirSchemeCorrespondence | 1de18d042b8ef6fd10f9cbffeab1d83e4c57f759 |

The checked reflows supersede the earlier exact-blob receipts for those
five modules at this revision. The integer contract was independently
qualified previously by run 47767974593, job 146457465416; the initial
unified scheme and codec by run 47837041558, job 146690582000.

## Functional obligations discharged

- Integer advice and decoder linearity, two-local advice, and exact
  integer retrieval for both branches. Integer operators agree with
  the actual Boolean hint vectors and scalar evaluations of linearPart.
- Occupied vector fixed-width roundtrip and injectivity, rejection of
  malformed lengths, public word-width bounds, actual concatenated bit
  budget and zero-width direct block.
- scheduledPrepared and scheduledCap select the same objects and cap
  as the existing scheduledRun. scheduled_scheme bundles dimensions,
  balanced cluster loads, supportOK, quantitative marker cap, integer
  and Boolean recovery, advice locality, block codec and global budget
  for all validGraph inputs and admissible rational parameters.
- scheduled_edge_coverage proves original edge membership iff there
  is a corresponding prepared incidence, and exact list cardinality.
  Direct branch also has ordered edge-list equality. This is not yet
  an explicit permutation/multiplicity or signed literal proof.
- scheduled_geographic_distance identifies the marker sum with actual
  endpoint distance and proves the advertised distance inequality.
- scheduled_run_eq removes all structural refusal branches for valid
  inputs: scheduledRun is precisely countPrepared on scheduledPrepared
  and scheduledCap, followed only by the existing signed-result check.
  It does not prove nonnegativity or exact count semantics.

## Remaining boundaries

This is a constructive functional scheme theorem over actual Prepared,
not a qualification of all of Theorem 6 in the separate #529 Fin-indexed
contract, nor a polynomial bit-time construction theorem. Remaining:
explicit address/edge multiplicity and signed literal interface receipts,
full formal contract adapter, polynomial construction cost, coefficient
semantics and advice-fibre enumeration for Theorem 1, occurrence-reduction
and outer composition, uniform physical bit-machine complexity and
native refinement. Do not infer ETH falsity from this result. No new
counting algorithm or change to countPrepared was introduced.

Replay .github/workflows/gir-core-qualification.yml on the exact head.
The workflow is core-only and does not require Mathlib.
