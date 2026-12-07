# Prepared retrieval and small-instance integration candidate

Base #536 63700e306694c58d52fe6ce73b240fb2ffc93a15. This is a draft, not a completed Theorem 6.
No existing runtime or verified source was changed.

## Qualified standalone bridge

GirOccupiedLookup.lean was locally compiled with the restored pinned
Lean 4.34.1 (all three toolchain chunks verified by SHA-256).
Git blob e954f4a0535c50e2b9f37f724601d371bdd38b37,
SHA-256 ef0bd4044bcf335c6072d83ce5276b9aa23898190dd33e7f696492bab044f107.
Five printed axiom checks use only propext and Quot.sound or subsets.
These prove unique occupied-address lookup, missing-address zero fill,
weighted sum reindexing, indicator counts, and zero-term filtering.
Replay: lean -o GirOccupiedLookup.olean GirOccupiedLookup.lean.

## Integration candidates (NOT kernel-qualified)

GirPreparedRetrieval imports the previous actual implementation and
the qualified bridge. It attempts the hintVector correspondence,
occupied-only recovery, public advice lookup and atOne recovery of the
two actual linearPart polynomials, and connects the filtered terms.
The final statement retains the explicit incidence and advice
correspondence hypotheses; discharge these using prepare and the
placement theorems, rather than assuming them in the final theorem.

GirSmallInstance proposes directPrepared: constant zero addresses for
all vertices and readers, no advice blocks, one unit coefficient and
zero marker for each incidence. directRun invokes countPrepared
unchanged. scheduledRun uses the existing graph-independent threshold
and the same k in both branches. No call to oracle or separate counting
algorithm. The direct branch may enumerate a cluster containing all n
variables; it is restricted to a parameter-dependent finite region.
This does not establish a uniform cost bound. Need to prove supportOK,
cluster bound with additive constant, direct retrieval, advice budget,
and shared counting correctness before promoting. The four #eval
expressions are proposed replay fixtures, not executed results.

Local network could not resolve raw.githubusercontent.com and the
repository's full GIR source/import closure was not restored into the
container in this invocation. The two integration modules are thus
unelaborated. The five generic proofs above are the only new checked
results. Replay the #536 source sequence, GirContraction, GirOccupiedLookup,
then GirPreparedRetrieval and GirSmallInstance; inspect all errors and
axiom outputs. Keep draft until exact source qualification.
