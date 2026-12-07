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
The executable Python script and full JSON receipt are supplied as
conversation artifacts; this note records their identities, not their
contents. They do not constitute a repository-local replay gate.

The runtime global advice condition is present in GirEmbedding.lean:
globalBudgetOK checks compactBudgetOK k d a (4*b) AND
b * (copies.length * adviceSizeRun k d) <= a*n.
admittedRun checks it before prepare/countPrepared; countRun deliberately
does not impose it (toy parameters). Do not conflate these interfaces.
