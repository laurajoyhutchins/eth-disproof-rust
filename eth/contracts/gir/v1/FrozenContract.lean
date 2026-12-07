import Init

/-! Candidate frozen GIR acceptance contract v1.
    This file defines the reference problem and a deterministic three-tape
    bit machine independently of all implementations. It asserts no GIR
    theorem. Human review and pinned kernel qualification precede freezing. -/
set_option autoImplicit false

namespace GIR.Contract.V1

structure CNF where
  n : Nat
  clauses : List (List (Fin n × Bool))

def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (assignments n).flatMap fun xs => [false :: xs, true :: xs]

def satisfies (F : CNF) (bits : List Bool) : Bool :=
  F.clauses.all fun C => C.any fun l => bits[l.1.val]?.getD false == l.2

/-- Exponential specification only; never a primitive machine operation. -/
def cnfCount (F : CNF) : Nat :=
  ((assignments F.n).filter (satisfies F)).length

def width3 (F : CNF) : Prop :=
  ∀ C ∈ F.clauses, C.length ≤ 3

/-- Count literal occurrences, including multiplicity and both signs. -/
def occurrences (F : CNF) (j : Fin F.n) : Nat :=
  F.clauses.foldl (fun acc C => acc + (C.filter fun l => l.1 == j).length) 0

/-- Leaf domain after terminal handling and occurrence reduction.
    The explicit density bound is redundant given the other hypotheses,
    but makes the intended size assumption reviewable. -/
def bounded3 (F : CNF) : Prop :=
  width3 F ∧
  (∀ C ∈ F.clauses, 0 < C.length) ∧
  (∀ j : Fin F.n, occurrences F j ≤ 3) ∧
  F.clauses.length ≤ 3 * F.n

inductive Symbol where
  | blank | zero | one
  deriving BEq, DecidableEq, Repr

abbrev Word := List Symbol

/-- Unary self-delimiting natural, including zero. -/
def unary (n : Nat) : Word := List.replicate n .one ++ [.zero]

def signBit (b : Bool) : Symbol := if b then .one else .zero

/-- Preserve ambient n, clause order, multiplicity, signs and empty clauses.
    Indices are zero-based; unary is deliberately simple and polynomial-size. -/
def encodeCNF (F : CNF) : Word :=
  unary F.n ++ unary F.clauses.length ++
    F.clauses.flatMap fun C =>
      unary C.length ++ C.flatMap fun l => unary l.1.val ++ [signBit l.2]

/-- Specification helper; the recursion fuel is NOT a machine cost or input. -/
def binaryAux : Nat → Nat → Word
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then [] else
      signBit (n % 2 == 1) :: binaryAux fuel (n / 2)

/-- Canonical unsigned little-endian output; zero is a single zero bit. -/
def encodeAnswer (n : Nat) : Word :=
  if n == 0 then [.zero] else binaryAux (n + 1) n

inductive Move where
  | left | stay | right
  deriving BEq, DecidableEq, Repr

/-- Nearest cells first in left/right; absent cells denote blank. -/
structure Tape where
  left : Word
  head : Symbol
  right : Word
  deriving Repr

def Tape.ofWord (w : Word) : Tape :=
  ⟨[], w.headD .blank, w.drop 1⟩

def Tape.writeMove (t : Tape) (s : Symbol) (d : Move) : Tape :=
  match d with
  | .stay => ⟨t.left, s, t.right⟩
  | .left => ⟨t.left.drop 1, t.left.headD .blank, s :: t.right⟩
  | .right => ⟨s :: t.left, t.right.headD .blank, t.right.drop 1⟩

/-- At halt the output head points at the first output bit. No nonblank
    cells may be hidden to its left; trailing blanks on the right are ignored. -/
def Tape.outputWord (t : Tape) : Option Word :=
  if t.left.all (fun s => s == .blank) then
    some ((t.head :: t.right).reverse.dropWhile (fun s => s == .blank)).reverse
  else none

structure Config where
  state : Nat
  input : Tape
  work : Tape
  output : Tape
  deriving Repr

/-- Finite table, no arithmetic, allocation, oracle or random-access opcode. -/
structure Transition where
  state : Nat
  readInput : Symbol
  readWork : Symbol
  readOutput : Symbol
  nextState : Nat
  writeInput : Symbol
  writeWork : Symbol
  writeOutput : Symbol
  moveInput : Move
  moveWork : Move
  moveOutput : Move
  deriving Repr

abbrev Program := List Transition

def Transition.matches (r : Transition) (c : Config) : Bool :=
  r.state == c.state && r.readInput == c.input.head &&
    r.readWork == c.work.head && r.readOutput == c.output.head

/-- State 1 starts; state 0 halts. First matching row wins. Missing rows
    outside state 0 are stuck, never successful halts. Each transition
    reads/writes one symbol per tape and moves each head by at most one cell. -/
def step (P : Program) (c : Config) : Option Config :=
  if c.state == 0 then none else do
    let r ← P.find? (fun r => r.matches c)
    some ⟨r.nextState,
      c.input.writeMove r.writeInput r.moveInput,
      c.work.writeMove r.writeWork r.moveWork,
      c.output.writeMove r.writeOutput r.moveOutput⟩

def initial (F : CNF) : Config :=
  ⟨1, Tape.ofWord (encodeCNF F), Tape.ofWord [], Tape.ofWord []⟩

/-- Fuel-free successful execution. Cost is exactly the number of physical
    transitions; malformed output and stuck states cannot witness success. -/
inductive Halts (P : Program) : Config → Word → Nat → Prop where
  | stop (c : Config) (out : Word) (h : c.state = 0)
      (ho : c.output.outputWord = some out) : Halts P c out 0
  | advance (c c' : Config) (out : Word) (steps : Nat)
      (h : step P c = some c') (tail : Halts P c' out steps) :
      Halts P c out (steps + 1)

/-- The artifact format is independent of Lean and Rust object layouts.
    Every field is encoded in fixed order, with natural state IDs unary. -/
def encodeSymbol : Symbol → Word
  | .blank => [.zero, .zero]
  | .zero => [.zero, .one]
  | .one => [.one, .zero]

def encodeMove : Move → Word
  | .left => [.zero, .zero]
  | .stay => [.zero, .one]
  | .right => [.one, .zero]

def encodeTransition (r : Transition) : Word :=
  unary r.state ++ encodeSymbol r.readInput ++ encodeSymbol r.readWork ++
  encodeSymbol r.readOutput ++ unary r.nextState ++ encodeSymbol r.writeInput ++
  encodeSymbol r.writeWork ++ encodeSymbol r.writeOutput ++ encodeMove r.moveInput ++
  encodeMove r.moveWork ++ encodeMove r.moveOutput

def encodeProgram (P : Program) : Word :=
  unary P.length ++ P.flatMap encodeTransition

def ExactOn (P : Program) (domain : CNF → Prop) : Prop :=
  ∀ F : CNF, domain F → ∃ steps : Nat,
    Halts P (initial F) (encodeAnswer (cnfCount F)) steps

/-- One fixed program, every positive rational exponential rate.
    The existential step count is an actual halting derivation, not an
    independently supplied cost function. Constants may depend on the rate. -/
def UniformOn (P : Program) (domain : CNF → Prop) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q →
    ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, domain F →
      ∃ steps : Nat, Halts P (initial F) (encodeAnswer (cnfCount F)) steps ∧
        steps ≤ C * ((encodeCNF F).length + 1)^d * 2^((p * F.n + q - 1) / q)

/-- Intermediate named leaf must work on precisely this domain. -/
def LeafAccepts (theLeaf : Program) : Prop :=
  UniformOn theLeaf bounded3

/-- Final named closed artifact. Exactness covers arbitrary finite CNF;
    the ETH time claim is on all width-at-most-three CNF, not just leaves.
    No existential program or external cost witness occurs in this contract. -/
def Accepts (theMachine : Program) : Prop :=
  ExactOn theMachine (fun _ => True) ∧ UniformOn theMachine width3

/-- Proof dependency policy; a separate trusted checker must enforce it.
    In particular sorryAx and additional custom axioms are forbidden. -/
def allowedAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

end GIR.Contract.V1
