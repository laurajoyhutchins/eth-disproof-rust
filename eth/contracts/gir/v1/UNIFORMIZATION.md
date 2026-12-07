# Uniformization and composition obligations (pre-freeze review)

## Success and parameter family

For each internal integer q >= 3, run the same parameterized GIR code.
Return a tagged result: success(count), refused, or exhausted. Prove
conditional exactness from structural admission (placementOK, balanceOK,
supportOK), exact retrieval and completed reconstruction on every success,
independently of any size or advice-size threshold. Nonnegative output
alone is not a correctness check. globalBudgetOK is an early-reject
performance gate of admittedRun, not a soundness premise: summing over
all advice vectors remains exact even when the budget is exceeded. The
explicit padding threshold proves eventual budget admission, never soundness.
Do not run the exponential specification within a GIR candidate.

For fixed q, prove eventual successful execution and an explicit rate
alpha(q) tending to zero. Bound every exponential term separately:
full and partial advice enumeration, low-degree J masks, cluster sums,
and any construction, sparsification or reduction overhead. In the paper
the leaf rate is 2 delta + 3 delta log2(e/delta) + 1/g; this is not a
qualified runtime theorem. Hidden multiplicative constants and polynomial
degrees may depend on q; hidden linear-in-N exponent coefficients may not.
Remark 9's construction accounting is asserted, not independently proved.

## Budgeted restart uniformization

Use a single costed-language implementation, compiled once to FinTM2.
Round i >= 1 restarts the brute-force candidate and each GIR candidate
3 <= q <= i with budget 2^i. Budget counts actual small-language work,
including initialization, copying, gates, input and output; charge fuel
maintenance and cleanup in the outer scheduler. No suspension, universal
interpreter, external fuel, or program family supplied at runtime.
Only tagged successes may return. The brute-force candidate is deliberately
separate from GIR and establishes all-input termination/exactness, including
small instances and general-width CNF. It is not the GIR leaf oracle.

If a fixed candidate q succeeds within T >= 1 metered steps, it finishes
by i* = max(3,q,ceil(log2 T)). With bounded work per budget unit and
charged input-copy/reset overhead, the scheduled budget sum through i*
is at most sum_{i<=i*} (i+1) 2^i <= 2(i*+1)2^i*.
Thus for fixed q the factor 2^q is constant, but log T is not; include
it in the polynomial overhead. Establish one polynomial overhead
exponent independent of q for the scheduler, primitive language and
compiler. With a bound of (inputLength+T+2)^c times q-dependent
constants, choose a candidate with rate <= epsilon/c (with slack for
any other exponential terms). This proves the one-machine every-rate
statement if all premises hold. No effective extraction of thresholds
or fixed-rate multiplicative constants is needed.

A proof of this lemma must refer to the actual compiled restart program
and its actual step semantics. No free-floating cost function.

## Practical regime

The guaranteed RIR witness has k >= 1152 already at local denominator
3, so g >= 2 gives g^(2k) >= 2^2304. The global tolerance schedule
uses an even larger local denominator. In any realistically runnable
input regime the guaranteed GIR threshold is unreachable; the separate
brute-force candidate is expected to win. This is a theoretical
uniformization construction, not a practical fast counter.
Test isolated A(q) with reduced-constant schedules, never count a
brute-force scheduler win as GIR evidence. Instrument and enforce
nondegeneracy as specified in the contract README.

## Composition is independent of the paper

Mazor–Pass Lemma 13 supplies non-disjoint decision branching; in rule 1
the second branch does not impose not-a. Corollary 11 is parameterized
by m rather than n. Neither establishes exact disjoint count composition
in the frozen domain. Qualify #532's disjoint sparsifier independently:
partition of satisfying assignments, termination, per-branch sparse
density, number of branches and total bit cost, exact occurrence-copy
bijection and unused-variable multiplier. Rate conversion from leaf N
to ambient n must charge all density and reduction factors. A full
candidate A(q) must include this composition or be confined to the
bounded3 leaf; the top-level every-rate proof needs a full candidate
family on width3.

## Coefficientwise identity

Separate these load-bearing obligations:
1. For a chosen axis a, the marked product term's t_a degree is exactly
   |J| because l and r are independent of t_a; prove multiplicity and
   exactness at the actual incidence-mask level, not merely an upper bound.
2. M_a contains the full reference coefficient for every exponent vector
   with t_a degree <= kappa. Prove the advice-fibre split, local expansion,
   convolution and cluster product; cancellation must not lose a
   coefficient. The scalar atOne identity proves neither assertion.
3. Show the total-degree support bound implies some low-degree axis.
   First-low-degree-axis ownership partitions the support, retaining
   each full signed coefficient once. Then evaluate at one and reconstruct
   the exact count; prove nonnegativity and the success gate.

These are proof obligations, not results. No change to the worker
implementation or to the accepted theorem strength is authorized here.
