import FrozenContract

/-! Candidate orientation fixtures; execute with the pinned Mathlib environment.
    This file is not imported by the frozen contract. -/
set_option autoImplicit false

namespace GIR.Contract.V1.Fixtures

open Turing.TM2.Stmt

def echo : Program where
  stackMax := 0
  labelMax := 0
  stateMax := 0
  inputStack := 0
  outputStack := 0
  main := 0
  initialState := 0
  m _ := halt

/-- Each label execution pops one bit and pushes it on the other stack.
    On empty input the state returns to zero and the machine halts. -/
def reverse : Program where
  stackMax := 1
  labelMax := 0
  stateMax := 2
  inputStack := 0
  outputStack := 1
  main := 0
  initialState := 0
  m _ := pop 0 (fun _ b => match b with
    | none => 0
    | some false => 1
    | some true => 2)
    (branch (fun v => v == 0) halt
      (push 1 (fun v => v == 2) (goto fun _ => 0)))

def traceSteps (P : Program) : Nat → Option P.toFinTM2.Cfg → Option P.toFinTM2.Cfg
  | 0, c => c
  | n + 1, c => traceSteps P n (c.bind P.toFinTM2.step)

def resultAt (P : Program) (w : Word) (steps : Nat) : Option Word := do
  let c ← traceSteps P steps (some (Turing.initList P.toFinTM2 w))
  if c.l.isNone then some (c.stk P.outputStack) else none

#guard resultAt echo [true,false,false] 1 == some [true,false,false]
#guard resultAt reverse [true,false,false] 4 == some [false,false,true]
#guard resultAt reverse [true,false,false] 3 == none

end GIR.Contract.V1.Fixtures
