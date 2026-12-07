# Costed language / compiler interface (candidate)

Status: design obligation, not an implemented compiler or proof.

## Source language

A fixed finite register file of finite bitstrings; one immutable input
register and one result register. Canonical unsigned integers are
little-endian binary (zero is one zero bit); signed values use sign and
magnitude with unique zero. Structured data use self-delimiting bitstrings
and lists, including sorted sparse polynomial association lists. No
opaque Lean functions, oracle instructions, hashing or arbitrary indexing.
The register identifiers, program labels and opcodes are finite syntax;
q, loop bounds, fuel, arithmetic operands and all input-dependent values
are data, never generated code or finite-control fields.

Core instructions: literal bit, clear, copy, read/pop/push at a register
end, bit Boolean operation, conditional on a bit, jump, halt. Derived
macros: length/lexicographic comparison, scan, append, binary add/sub,
schoolbook multiply/divide, increment/decrement, bounded traversal.
All macros lower to the same core, with explicit loops; dynamic lists
are scanned, never treated as constant-time arrays. A literal is a
fixed finite bitstring, not an arbitrary Nat computation. Source
procedures inline or use statically specified return labels and explicit
data stacks. No host recursion or host integer semantics is credited.

## Operational and cost semantics

Define source Config as label, bitstring registers and explicit data
stack(s), with a deterministic next instruction relation. A core step
does at most bounded bit work, except bulk copy/clear which must be
expanded or charged 1 + length of every bitstring copied or erased.
For macros the authoritative cost is the sum of core steps in their
lowering, not an independent cost function: scan/copy/comparison are
linear in scanned lengths, binary add/sub linear in operand lengths,
schoolbook multiplication/division polynomial in operand lengths.
Charge every intermediate bit, index scan, loop counter, initialization,
allocation, cleanup, input/output and register traversal. No arithmetic
or list operation is an opaque unit-cost step.

Use a source-level counted execution relation whose cost index is derived
from the actual instruction sequence. The budgeted block is source
syntax: internally store binary remaining fuel, check/decrement per core
work unit, return exhausted before executing a unit that exceeds the
budget. A bulk operation must lower to interruptible core steps.
Meter maintenance itself, input copying, reset and scheduler work are
charged in the enclosing source cost; do not recursively meter the
meter with its own counter. Distinguish the inner work-unit budget from
the full source cost. An exhausted or refused block cannot export a
success tag. Brute force is a separate exact candidate. All of this
compiles to one closed machine.

## Compiler theorem target

For a well-formed fixed source program S, compile S once into a closed
restricted FinTM2 artifact. For every successful source execution on
input w, with actual source cost t and output out, prove:

    HaltsWithin (compile S) w out
      (c0 * (t + w.length + 1)^6 + c2)

with c0,c2 natural constants depending only on S. Exponent 6 is a
deliberately conservative proposed literal target, NOT an established
bound; revise it only by reviewed compiler-spec amendment if needed.
The constants cannot depend on runtime q, input or fuel. A compiler
theorem must quantify over the same fixed S and all inputs; no
q-specialized compiler outputs. Also prove step simulation, failure/
exhaustion correspondence for bounded blocks, canonical final cleanup,
and trace instrumentation preservation. Qualify program serialization
and Rust interpretation against FinTM2, not an alternate implementation.
The final contract remains independent of compiler implementation.

## Counters and fixtures

Instrument the source syntax with explicit binary counters maintained by
the same charged instructions. In isolated reduced-parameter runs
require (not merely report) at least two nonempty clusters in a relevant
axis, positive advice candidates, nonzero remote marked terms, and where
specified multiple copies, nonempty advice-fibre partitions, nonzero
signed cancellation and ownership by an axis other than zero. Compare
the full coefficients and trace with an independent exact toy reference.
Include malformed encodings, refusals, exhausted budgets and terminal
CNFs. Reduced schedules are not the proof-carrying asymptotic schedule.

The exact Mathlib source at d13f23b723b8a846827a245b89c10fc7d3f11612
defines stepAux as a recursion over a finite Stmt tree, and step invokes
it once for the current label. Cost unit = one TM2 step, not a bit
operation. The input and output stack top is the list head. The compiler
must preserve that convention and clear all other stacks and restore
initial local state at canonical halt. Include an identity/echo and a
two-stack reverse fixture with a non-palindromic bit word.
