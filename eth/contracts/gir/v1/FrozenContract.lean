import Mathlib.Computability.TuringMachine.Computable

/-! Candidate frozen GIR acceptance contract v1.
    This file defines the reference problem and the pinned Mathlib finite-stack
    machine independently of all implementations. It asserts no GIR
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
    Clause density is a derived lemma, not an additional assumption. -/
def bounded3 (F : CNF) : Prop :=
  width3 F ∧
  (∀ C ∈ F.clauses, 0 < C.length) ∧
  (∀ j : Fin F.n, occurrences F j ≤ 3)

/-- Input and output stacks are lists, with the top at the head.
    The first encoded bit is the first bit popped from the input stack. -/
abbrev Word := List Bool

/-- Unary self-delimiting natural, including zero. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

def signBit (b : Bool) : Bool := b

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
  if n == 0 then [false] else binaryAux (n + 1) n

/-- All data alphabet types are Bool, including the work stacks.
    FinTM2 alone only requires a finite input alphabet. The restricted
    wrapper also fixes finite labels and finite local state, so no
    unbounded datum can be manipulated by a local transition function. -/
structure Program where
  stackMax : Nat
  labelMax : Nat
  stateMax : Nat
  inputStack : Fin (stackMax + 1)
  outputStack : Fin (stackMax + 1)
  main : Fin (labelMax + 1)
  initialState : Fin (stateMax + 1)
  m : Fin (labelMax + 1) →
    Turing.TM2.Stmt (fun _ : Fin (stackMax + 1) => Bool)
      (Fin (labelMax + 1)) (Fin (stateMax + 1))

/-- The sole operational semantics is the pinned Mathlib FinTM2 step.
    One TM2 step executes one fixed finite statement tree, not one bit
    operation. This embedding is field-for-field, with no program rewriting. -/
def Program.toFinTM2 (P : Program) : Turing.FinTM2 where
  K := Fin (P.stackMax + 1)
  k₀ := P.inputStack
  k₁ := P.outputStack
  Γ := fun _ => Bool
  Λ := Fin (P.labelMax + 1)
  main := P.main
  σ := Fin (P.stateMax + 1)
  initialState := P.initialState
  m := P.m

/-- A successful execution reaches Mathlib's canonical halted
    configuration with the specified output, in at most the given
    number of actual steps. No external fuel or cost function. -/
def HaltsWithin (P : Program) (input output : Word) (bound : Nat) : Prop :=
  Nonempty (Turing.TM2OutputsInTime P.toFinTM2 input (some output) bound)

def ExactOn (P : Program) (domain : CNF → Prop) : Prop :=
  ∀ F : CNF, domain F → ∃ bound : Nat,
    HaltsWithin P (encodeCNF F) (encodeAnswer (cnfCount F)) bound

/-- One fixed closed program, all positive rational exponential rates.
    The bound is connected to the actual Mathlib operational semantics. -/
def UniformOn (P : Program) (domain : CNF → Prop) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q →
    ∃ C d : Nat, 0 < C ∧ ∀ F : CNF, domain F →
      HaltsWithin P (encodeCNF F) (encodeAnswer (cnfCount F))
        (C * ((encodeCNF F).length + 1)^d * 2^((p * F.n + q - 1) / q))

/-- Intermediate named leaf must work on precisely this domain. -/
def LeafAccepts (theLeaf : Program) : Prop :=
  UniformOn theLeaf bounded3

/-- Final named closed artifact. Exactness covers arbitrary finite CNF;
    the ETH time claim is on all width-at-most-three CNF, not just leaves.
    Behavior on words outside the image of encodeCNF is unconstrained. -/
def Accepts (theMachine : Program) : Prop :=
  ExactOn theMachine (fun _ => True) ∧ UniformOn theMachine width3

/-- Proof dependency policy; a separate trusted checker must enforce it. -/
def allowedAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

end GIR.Contract.V1
