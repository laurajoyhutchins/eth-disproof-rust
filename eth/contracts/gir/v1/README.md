# GIR acceptance contract v1 (candidate)

This is the artifact proposed for human review **before** closing GIR's
proof obligations. It does not establish the theorem and is not frozen yet.
It is independent of the active implementation stack and draft #529.

## What the contract says

`FrozenContract.lean` owns the problem type, reference count, input/output
encodings, leaf and final domains, deterministic operational semantics,
program serialization, exactness and uniform-time acceptance predicates,
and proof axiom whitelist. Its sole import is Lean core `Init` (pin in
manifest.json). The executable specification of the reference count is
exponential; it is not a machine instruction or permitted fast-leaf oracle.

- `bounded3`: width at most three, no empty clause, at most three
  literal occurrences per ambient variable (both signs, multiplicity
  counted), and at most 3n clauses. Terminal empty-clause cases are handled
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
  A successful execution is a fuel-free Halts derivation whose index is
  its physical transition count. A missing transition is not a success.

The cost bound uses canonical input length for the polynomial factor and
ambient variable count for the exponential factor. The unary CNF encoding
is deliberately elementary and polynomial in n and the ordinary input
size. No attempt is made to optimize that encoding. Explicitly prove
encoding injectivity and equivalence with the upstream SAT reference, as
well as the deterministic uniqueness of successful output and step count,
before accepting the contract.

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

Export encodeProgram(theMachine) in the fixed manifest format (one ASCII
0/1 character per bit, no trailing newline). Independently verify decoding,
round trip and exact bytes from the named Lean value; pin its SHA-256 and
source revision in a separate release receipt. Rust must load those exact
bytes and interpret the specified table, not independently choose a
counter with the same name. A later optimized Rust realization needs a
semantic refinement to this artifact; wall time is not the theorem cost.
The leaf artifact is a named intermediate; require a checked compilation
or composition link between it and the final machine, not two unrelated
correct algorithms.

## Shared machine acceptance gate (P0)

Propose a fresh, minimal shared physical semantics rather than make GIR
depend on the unfinished QueryStream track. The contract has three
two-way tapes, a ternary alphabet, a finite ordered transition table and
one transition per tick. No arithmetic, lookup, copying or allocation
primitive has unit cost. The table is fixed for a closed program; a
linear scan of that fixed table adds only a program-dependent constant
in an interpreter. All tape movement, reads and writes are physical.
State 1 is start, state 0 is halt. The output head must be positioned at
the first output bit; no nonblank data may be hidden to its left.

Promote the shared machine and its interpreter/refinement to their own
acceptance gate. Reuse existing QueryStream bit-machine infrastructure
only where a proven semantic translation is available; do not block
the GIR proof on finishing the original QueryStream execution.

The costed computational layer should start with schoolbook binary
arithmetic, linear scans, explicitly encoded lists and sorted sparse
polynomial association lists. Charge signed coefficient bit widths,
intermediate storage and all construction, traversal, allocation and
output work. Prove both semantic and polynomial simulation overhead.
A polynomial overhead in the *total* subexponential running time
preserves the every-rate bound by invoking it at a correspondingly
smaller rate. Do not assume a polynomial in an unbounded or unmetered
space quantity is harmless.

## Test gate

Before qualification, require independent reference comparisons on
nondegenerate reduced-constant schedules using the same implementation
and the same semantics, explicitly distinct from the proof-carrying
schedule. At least one fixture must exercise each of: multiple nonempty
clusters; nonzero distant retrieval coefficients; more than one advice
copy; actual advice-fibre splits; multiple ownership axes; signed
cancellation; repeated occurrences; unused variables; and terminal
cases. A fixture receipt must demonstrate that the intended path was
reached (not merely a correct final count); compare intermediate
coefficients and primitive execution traces. Test stuck machines,
incorrect output encoding, wrong answers, and fuel exhaustion as
refusals in the executable interpreter. Reduced schedules do not prove
the universal cost bound.

## Freeze and review protocol

The candidate manifest records the actual Git blob SHA-1 of
FrozenContract.lean and the source commit, not a hypothetical future
program hash. Recompute locally with:

```sh
git hash-object eth/contracts/gir/v1/FrozenContract.lean
git show aca4fa5677222e72390e27032d48c9a36f89966d:eth/contracts/gir/v1/FrozenContract.lean
```

Before freezing, run pinned Lean elaboration, audit the definitions by
hand (including the upstream CNF/count bridge and both encodings),
establish basic operational semantics facts, and publish an independent
checker replay. Approve a specific commit containing the contract,
manifest and trusted checker. Pin that approved commit outside worker
control (protected ref or separately recorded human-approved commit).
CI must compare the candidate's contract to that trusted revision, not
just compare its working-tree file against its working-tree manifest.
The latter would permit an agent to change both together. Contract
changes require separate human review, versioning and a new external pin;
workers may not update the approved pin.

The final acceptance job must additionally enforce exact named theorem
types, axiom closure, source and artifact hashes, and all-input
correctness and cost on the same closed program. These enforcement
tools, protected refs, independent replay, actual program bytes and
proofs are not delivered in this skeleton. The current source is a
candidate, not yet kernel-qualified; the manifest records those gates
as incomplete.
