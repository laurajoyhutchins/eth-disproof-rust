# Independent coefficient falsification (toy parameters)

Executed a Python exact-integer translation against the mathematical
definitions of GirGeographicCount.lean and GirLinear.lean at
PR #536 head 63700e306694c58d52fe6ce73b240fb2ffc93a15.
Seed 347; g=2; k=1,2,3; d=0,1. Compare the direct global-assignment
marked polynomial for each advice eta against each axis-truncated
cluster product summed over gamma and incidence selections, then the
sum of the first-low-degree-axis-owned coefficient maps. Also assert
that each nonzero selection polynomial has axis-degree exactly |J|
and the final count equals exhaustive SAT counting.

40 cases: 20 planted k=2 cases with one or two copies, 16 random
cyclic-placement CNFs, 4 planted k=3,d=1 cases. All d=0 advice
vectors were checked; d=1 uses all attainable vectors plus four
unattainable vectors per case. Feasible gamma splits only were
enumerated (infeasible splits necessarily fail localChecks).
Planted cases use compatible masks and explicit support checks,
not the asymptotic global advice budget. The random cyclic model
is an independent translation, not an exact Lean execution trace.

| Measured quantity | Total |
| --- | ---: |
| Cases | 40 |
| Advice/ownership comparisons | 598 |
| Axis coefficient-map comparisons | 1820 |
| Reference nonzero coefficients | 223 |
| Negative reference coefficients | 71 |
| Nonzero remote linear terms | 52 |
| Axes with two nonempty variable clusters | 93 |
| Selected-mask evaluations after feasible-fibre filtering | 17937 |
| Nonzero selected-mask polynomials with nonempty J | 311 |
| Nonempty ownership maps on nonzero axes | 5 |

No mismatch. These are nondegenerate algebraic checks, not a proof
of either identity, a Lean kernel replay, evidence of global budget
admission, or an asymptotic execution. The coefficient reference and
cluster path share the translated retrieval coefficients and polynomial
arithmetic. Further independent checking of the decoder and direct
execution of the Lean definitions remain required.

Script SHA-256: c4b08e67c9a85db50c8d8f2639f8777513d8a733e554420f702254508be6f2cc
Receipt SHA-256: b7408668d73b10c910fa003630e71729b566dbdf51871f06a1e724de389db00c
The original executable Python script and receipt are committed under audit/.
The strengthened V2 script and receipt supersede the numerical coverage
above while preserving the original 40 seeded cases.

The runtime global advice condition is present in GirEmbedding.lean:
globalBudgetOK checks compactBudgetOK k d a (4*b) AND
b * (copies.length * adviceSizeRun k d) <= a*n.
admittedRun checks it before prepare/countPrepared; countRun deliberately
does not impose it (toy parameters). Do not conflate these interfaces.

## Strengthened audit V2 (executed)

- Original 40 cases retained; 2,000 targeted seeds (0..1999) with
  overlapping masks force non-first-axis ownership. These are variations
  of a planted two-unit-clause geometry, not 2,000 distinct structures.
- 17,320 honest decoder checks: independently sum the signed subset
  decoder over the actual occupied database and compare with the
  requested variable bit and translated linear decoder.
- 2,040 direct end-to-end checks of sum_eta Phi^eta(1) versus exhaustive
  SAT count, independently of the owned map evaluation; all passed.
- 25,820 axis coefficient-map comparisons, 6,598 ownership comparisons,
  2,005 non-first-axis ownership events; zero mismatches.
- All four injected defects detected: strict owner cutoff, remote degree
  increment, remote factor assigned to predicate cluster, missing owner
  tie-break. See exact failure witness in the JSON receipt.

The original Lean #531 fixture GirGeographicTests.lean already calls
countRun on eight cases against the separate GIR.Counting.oracle,
and tests countPrepared on a hand-placed remote copy. It was a
historical scalar differential run, not a direct coefficient replay of
the 40 cases or a bridge to frozen cnfCount.

The Python experiment still shares the model's algebraic formulation;
it is not a third implementation derived independently from the paper.

Replay the exact scripts from this directory:

    python3 audit/gir_coeff_audit_v2.py --seeds 2000 --out /tmp/gir-audit
    cmp /tmp/gir-audit/gir_coeff_receipt_v2.json audit/gir_coeff_receipt_v2.json
    sha256sum /tmp/gir-audit/gir_coeff_cases.json
    python3 audit/generate_lean_replay.py /tmp/gir-audit/gir_coeff_cases.json /tmp/GirCoefficientReplay.lean

The generator rejects any JSON whose SHA-256 differs from the 40-case
export pinned in manifest.json. The Lean driver calls prepare,
hintVector, linearPart, clusterSum, foldChoices, foldMasks and owner
from actual pinned GirGeographicCount. It checks reference and axis
coefficient maps, actual honest decoding and final count. Feasible
gamma ranges only are enumerated; d=1 includes all attainable eta plus
sampled impossible eta. It is not full large-instance countPrepared.

Direct Lean replay passed on December 7, 2026. GitHub Actions run
47840563872, job 146702792504, workflow head
47d6389fa0f2afcd331741344d59ff785265b114. Inspection of the actual job log
confirmed the Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52,
all case IDs 0..39 reporting coefficient replay passed, and the final
GIR_COEFFICIENT_REPLAY=PASSED marker. The job regenerated and hash-checked
the case export and compared the V2 Python receipt before invoking Lean.
This is a finite differential check of the pinned GIR modules, not a
universal proof, independent kernel checker, or qualification of the
Mathlib-based frozen contract. No contract freeze or compiler bound proof.
GlobalBudgetOK is a performance-only early rejection gate, not an
exactness hypothesis.
