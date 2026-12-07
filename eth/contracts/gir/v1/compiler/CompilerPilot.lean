import FrozenContract

/-! Pilot lowering of a finite bit-stack instruction language to the
    reviewed FinTM2 wrapper. All operands in the syntax are finite labels,
    stack indices or Boolean literals. One source transition lowers to
    one TM2 label step; this does not yet implement budgeted blocks or
    establish a whole-language overhead theorem. -/

set_option autoImplicit false

namespace GIR.CompilerPilot

open GIR.Contract.V1
open Turing.TM2.Stmt

inductive Instr (k l : Nat) where
  | push : Fin (k+1) → Bool → Fin (l+1) → Instr k l
  | popBranch : Fin (k+1) → Fin (l+1) → Fin (l+1) → Fin (l+1) → Instr k l
  | jump : Fin (l+1) → Instr k l
  | halt : Instr k l
  deriving Inhabited

structure Source where
  stackMax : Nat
  labelMax : Nat
  inputStack : Fin (stackMax+1)
  outputStack : Fin (stackMax+1)
  main : Fin (labelMax+1)
  code : Fin (labelMax+1) → Instr stackMax labelMax

structure Config (k l : Nat) where
  pc : Option (Fin (l+1))
  regs : Fin (k+1) → Word

def step (S : Source) (c : Config S.stackMax S.labelMax) :
    Option (Config S.stackMax S.labelMax) :=
  c.pc.map fun pc =>
    match S.code pc with
    | .push r b next => ⟨some next, Function.update c.regs r (b :: c.regs r)⟩
    | .popBranch r empty zero one =>
      let next := match (c.regs r).head? with
        | none => empty
        | some false => zero
        | some true => one
      ⟨some next, Function.update c.regs r (c.regs r).tail⟩
    | .jump next => ⟨some next, c.regs⟩
    | .halt => ⟨none, c.regs⟩

abbrev Stmt (k l : Nat) :=
  Turing.TM2.Stmt (fun _ : Fin (k+1) => Bool) (Fin (l+1)) (Fin 3)

def resetJump {k l : Nat} (next : Fin (l+1)) : Stmt k l :=
  load (fun _ => 0) (goto fun _ => next)

def lowerInstr {k l : Nat} : Instr k l → Stmt k l
  | .push r b next => push r (fun _ => b) (resetJump next)
  | .popBranch r empty zero one =>
    pop r (fun _ b => match b with
      | none => 0
      | some false => 1
      | some true => 2)
      (branch (fun v => v == 0) (resetJump empty)
        (branch (fun v => v == 1) (resetJump zero) (resetJump one)))
  | .jump next => resetJump next
  | .halt => load (fun _ => 0) halt

def compile (S : Source) : Program where
  stackMax := S.stackMax
  labelMax := S.labelMax
  stateMax := 2
  inputStack := S.inputStack
  outputStack := S.outputStack
  main := S.main
  initialState := 0
  m pc := lowerInstr (S.code pc)

def init (S : Source) (w : Word) : Config S.stackMax S.labelMax :=
  ⟨some S.main, fun r => if r = S.inputStack then w else []⟩

/-- Embedding of source configurations. The local finite state is reset
    at the end of every lowered instruction. -/
def embed (S : Source) (c : Config S.stackMax S.labelMax) :
    (compile S).toFinTM2.Cfg :=
  ⟨c.pc, 0, c.regs⟩

/-- Finite fixture driver: checks every visited source/target state,
    including actual stacks and labels, and canonical final cleanup.
    The cap is a TEST LIMIT, not an implementation of source metering. -/
def checkTrace (S : Source) (cap : Nat) (w expected : Word) :
    Except String Nat := do
  let P := (compile S).toFinTM2
  let mut src := init S w
  let mut dst := Turing.initList P w
  for tick in List.range (cap+1) do
    if src.pc != dst.l || dst.var != 0 ||
      !(List.finRange (S.stackMax+1)).all
        (fun r => src.regs r == dst.stk r) then
      throw s!"state mismatch at {tick}"
    if src.pc.isNone then
      if dst.stk S.outputStack != expected then throw "output mismatch"
      if !(List.finRange (S.stackMax+1)).all
        (fun r => r == S.outputStack || (dst.stk r).isEmpty) then
        throw "noncanonical halt: scratch data remains"
      return tick
    match step S src, P.step dst with
    | some src', some dst' =>
      src := src'
      dst := dst'
    | _, _ => throw "premature halt"
  throw "test limit exhausted"

end GIR.CompilerPilot
