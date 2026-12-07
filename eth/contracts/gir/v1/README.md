# GIR acceptance contract v1 (candidate)

This is the artifact proposed for human review **before** closing GIR's
proof obligations. It does not establish the theorem and is not frozen yet.
It is independent of the active implementation stack and draft #529.

## What the contract says

`FrozenContract.lean` owns the problem type, reference count, input/output
encodings, leaf and final domains, a finite-bit-alphabet FinTM2 wrapper,
exactness and uniform-time acceptance predicates, and proof axiom whitelist.
Its sole direct import is pinned Mathlib `Computability.TuringMachine.Computable`.
The artifact serialization is a separate release-gate obligation. The executable specification of the reference count is
exponential; it is not a machine instruction or permitted fast-leaf oracle.

- `bounded3`: width at most three, no empty clause, at most three
  literal occurrences per ambient variable (both signs, multiplicity
  counted). The bound of 3n clauses must be derived, not assumed. Terminal empty-clause cases are handled
  outside the leaf. Unused variables remain part of the input count.
- `width3`: all width-at-most-three CNF, including empty clauses,
  arbitrary clause multiplicity and arbitrary density. Disjoint
  sparsification and occurrence reduction must reach the stated leaf
  domain and preserve counts, including unused-variable factors.
- `Accepts`: exact halting count on every finite CNF and a uniform
  subexponential time bound on every width3 input. No general-width
  subexponential claim is made. General-width exactness is an additional
  repository requirement, not a consequence of the GIR leaf alone.
- One fixed closed program for all input sizes and all positive rational
  rates. No advice depending on the input, externally supplied fuel,
  separate cost function, or rate-dependent external program is allowed.
  A successful execution is a witness of Mathlib TM2OutputsInTime
  reaching its canonical halted configuration with exact output.

The cost bound uses canonical input length for the polynomial factor and
ambient variable count for the exponential factor. The unary CNF encoding
is deliberately elementary and polynomial in n and the ordinary input
size. No attempt is made to optimize that encoding. Explicitly prove
encoding injectivity and equivalence with the upstream SAT reference
before accepting the contract. Determinism follows from the pinned step
function; do not introduce a new determinism assumption.

## Named artifact gate

Once the implementation exists, the acceptance checker must import the
reviewed contract and the implementation and type-check these declarations
against the *exact* reviewed predicates (not implementation-local copies):

```lean
example : GIR.Contract.V1.Program := GIR.Implementation.theMachine
example : GIR.Contract.V1.Accepts GIR.Implementation.theMachine :=
  GIR.Implementation.theMachine_correct
example : GIR.Contract.V1.LeafAccepts GIR.Implementation.theLeaf :=
  GIR.Implementation.theLeaf_correct

#print axioms GIR.Implementation.theMachine_correct
#print axioms GIR.Implementation.theLeaf_correct
```

The checker must reject any dependency outside the frozen whitelist,
including sorryAx, and independently replay the kernel environment. Merely
printing an axiom list is not an assertion. Inspect the transitive
dependency closure of program definitions as well as proof declarations;
the closed program must be computational data without noncomputable
choice, external implementations or opaque oracle hooks. Proof use of
the three standard axioms in the whitelist is allowed, not computational
use of choice.

Export a canonical finite representation of the named program: stack,
label and state cardinalities and IDs, statement trees and complete finite
truth tables for every embedded function. Define and qualify a serializer,
decoder, round trip and Lean-to-Rust interpreter correspondence before
pinning its SHA-256. No serializer is yet frozen. Rust must execute those
exact bytes, not independently choose a counter with the same name.
The leaf artifact needs a checked composition link to the final machine.

## Shared machine acceptance gate (P0)

Use the repository's pinned Mathlib FinTM2 semantics, not a second machine
model. All stacks have Bool alphabet; labels and local state are Fin types.
This restriction is essential: Mathlib FinTM2 itself requires finiteness of
the input alphabet only. The canonical halted configuration resets local
state and empties other stacks. The named program must perform that cleanup
within its time bound. Stack top is the head of the list. The field-for-field
embedding Program.toFinTM2 is part of the reviewed surface. Inputs outside the canonical encoding are unconstrained.

The acceptance cost unit is one TM2 step, not a bit operation or a
physical tape transition. One FinTM2 step runs a fixed statement tree,
consisting of bounded local
stack operations and finite-state functions. For a single fixed closed
program this is constant-factor primitive stack work. Justify polynomial
simulation on a conventional bit-tape machine by storing the fixed finite
collection of stacks on tape and scanning to each top; total live stack
length is bounded by input length plus a fixed constant times steps.
A detailed quantitative Mathlib TM2-to-TM1 theorem is not a prerequisite
for choosing this cost model, but the polynomial model-equivalence
argument must be independently reviewed and recorded.

Build one verified compiler from a small first-order costed language to
FinTM2, not individual ad hoc machine implementations of GIR operations.
Use schoolbook arithmetic, linear scans and sorted association lists.
Meter data movement, coefficient widths, copying, input preparation,
allocation and output. Prove a uniform polynomial compiler overhead with
exponent independent of candidate q. The compiler and interpreter are a
promoted shared acceptance gate, independent of QueryStream.

## Test gate

Before qualification, require independent reference comparisons on
nondegenerate reduced-constant schedules using the same implementation
and the same semantics, explicitly distinct from the proof-carrying
schedule. At least one fixture must exercise each of: multiple nonempty
clusters; nonzero distant retrieval coefficients; more than one advice
copy; actual advice-fibre splits; multiple ownership axes; signed
cancellation; repeated occurrences; unused variables; and terminal
cases. The instrumented isolated candidate must enforce nondegeneracy with checked
counters: at least two nonempty clusters, at least one enumerated advice
candidate, and at least one nonzero marked distant incidence. Additional
fixtures must require the relevant copy, fibre and ownership counters.
A passing final count alone is insufficient. Compare intermediate
coefficients and machine traces; do not test the fast path solely via the
scheduler, where brute force may win. Test malformed outputs, wrong answers, gate failures and exhausted
internal budgets; none can become successful GIR candidates. Reduced schedules do not prove
the universal cost bound.

## Freeze and review protocol

The candidate manifest records the actual Git blob SHA-1 of
FrozenContract.lean and the source commit, not a hypothetical future
program hash. Recompute locally with:

```sh
git hash-object eth/contracts/gir/v1/FrozenContract.lean
git show aa7e184c3eab28c0e2dbca644314b9c4d5c149d8:eth/contracts/gir/v1/FrozenContract.lean
sha256sum eth/contracts/gir/v1/FrozenContract.lean
```

Before freezing, run pinned Lean elaboration, audit the revision 1 to revision 2/3 definitions diff by
hand (including the upstream CNF/count bridge and both encodings),
establish basic operational semantics facts, and publish an independent
checker replay. Approve a specific commit containing the contract,
manifest and trusted checker. Pin that approved commit outside worker
control (signed protected tag with worker tokens denied writes).
CI must compare the candidate's contract to that trusted revision, not
just compare its working-tree file against its working-tree manifest.
The latter would permit an agent to change both together. Contract
changes require separate human review, versioning and a new external pin;
workers may not update the approved pin. Require CODEOWNERS review and
repository rulesets restricting contract and checker changes. Neither a
CODEOWNERS file alone nor a mutable in-tree manifest provides enforcement.
See CHANGELOG.md for pre-freeze changes; post-freeze amendments require a
new version, justification, semantic diff, review and independent replay.
Retain old approved versions and invalidate dependent qualification receipts.

The final acceptance job must additionally enforce exact named theorem
types, axiom closure, source and artifact hashes, and all-input
correctness and cost on the same closed program. These enforcement
tools, protected refs, independent replay, actual program bytes and
proofs are not delivered in this skeleton. The current source is a
candidate, not yet kernel-qualified; the manifest records those gates
as incomplete.

## Specification edge cases

Empty CNF counts 2^n; any empty clause counts zero; n=0 gives one
assignment. Duplicate literals and tautologies retain normal Boolean
semantics, while occurrence bounds count literal slots, not clauses.
Out-of-range indices are excluded by Fin n. Unused ambient variables
are counted; occurrence reduction must prove the exact 2^unused factor.
These are required lemmas and fixtures, not newly qualified results.

See [uniformization and composition obligations](UNIFORMIZATION.md) for
proof-layer requirements; they do not weaken the frozen machine target.

See [compiler specification](COMPILER.md) for the proposed source syntax,
costed operational semantics, compiled metering and literal overhead exponent.
[OrientationFixtures.lean](OrientationFixtures.lean) defines candidate echo
and reverse checks against the actual FinTM2 step; not yet replayed.
The [coefficient audit](COEFFICIENT-AUDIT.md) records the independent toy
falsification result and its limitations.
