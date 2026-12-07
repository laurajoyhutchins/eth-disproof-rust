# GIR: collision freedom, copy capacity and geographic admission

Exact base #534: e5255327e843d43f14659f5ab1b2e02387c6315f. No changes to the allocator or the counting
algorithm. GirPlacementAdmission.lean Git blob
092818737cc86ff3c011b8e0931899c0998f58e2, SHA-256
9ac3308197909de15e3526300d3fab41f1641203bf9c54e31b17c0e12f2f05ba.
Locally compiled with Lean 4.34.1; 28 printed theorem axiom checks
contain only propext, Classical.choice, Quot.sound or subsets thereof.
Two concrete gate statements proved by instantiating universal theorems
with decidable validity hypotheses; these are not independent evaluator tests.
Replay the #534 sequence and append GirPlacementAdmission. No Mathlib
imports. The proof-only universes are never used by the runtime allocator.

## Obligations discharged

- place_admitted: placementOK succeeds for all validGraph inputs, g>=2, k>0.
- place_collision_free: every occupied copy has distinct masks.
- place_copy_capacity: each occupied copy fits in databaseSizeRun k.
- place_copies_bound: exact second conjunct of balanceOK, including
  partly filled blocks. Combined with #534, place_balance_admitted proves
  balanceOK unconditionally on validGraph and g>0.
- padding_arithmetic: for K=g^(2k), L=choose(2k,k), T=occurring types,
  R=occupied copies, R*L <= 3*n + 3*K + 3*K^2*T + K^2*L.
- occurring_types_bound: T<=1+K+K^2+K^3, since each sorted reader type
  is a list of at most three valid addresses.
- paddingThreshold: C=3*K+3*K^2*(1+K+K^2+K^3)+K^2*L, independent of graph.
- universal_geographic_admission: at the explicit rational RIR
  parameters for delta/4, all three actual gates placementOK, balanceOK,
  globalBudgetOK pass for validGraph inputs of size n>=C. Local budget
  and R*L<=4*n give the serialized global advice bound <=delta*n.

## Remaining boundaries

This is a sufficient large-instance threshold, not a practical crossover.
The small-instance policy is not constructed. The supportOK gate and
the occupied-copy exact decoder/locality assembly still require proofs
against the actual prepared coefficients. Theorem 6 as a whole is not
yet discharged; the coefficient-level counting theorem and uniform
bit-cost proof are also outstanding. The conservative threshold must be
accounted for in the uniform schedule. No fallback algorithm introduced.
