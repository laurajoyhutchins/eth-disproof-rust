import QueryStreamConstructiveLeaf

/-! Meter the actual represented arithmetic. The cost field preserves the
original RingProgram receipt (including its entry charges); operation counts
are additional logical events at this coefficient-ring boundary, not bit costs.
No extra traversal of the numerical operands is used to estimate their costs. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMeteredArithmetic

open SubexpSymbolicCost QueryStreamConstructiveLeaf
open scoped BigOperators

structure Work where
  cost : ℕ := 0
  adds : ℕ := 0
  muls : ℕ := 0
  zeros : ℕ := 0
  ones : ℕ := 0
  entries : ℕ := 0
  deriving DecidableEq, Repr

def Work.merge (a b : Work) : Work :=
  ⟨a.cost+b.cost, a.adds+b.adds, a.muls+b.muls, a.zeros+b.zeros,
    a.ones+b.ones, a.entries+b.entries⟩

abbrev Result (C : Type*) := C × Work

def erase {C : Type*} (x : Result C) : C × ℕ := (x.1,x.2.cost)

def zeroRun {C : Type*} (ops : RingProgram C) : Result C :=
  let out := ops.zeroRun
  (out.1,{cost := out.2, zeros := 1})

def oneRun {C : Type*} (ops : RingProgram C) : Result C :=
  let out := ops.oneRun
  (out.1,{cost := out.2, ones := 1})

def addRun {C : Type*} (ops : RingProgram C) (a b : C) : Result C :=
  let out := ops.addRun a b
  (out.1,{cost := out.2, adds := 1})

def mulRun {C : Type*} (ops : RingProgram C) (a b : C) : Result C :=
  let out := ops.mulRun a b
  (out.1,{cost := out.2, muls := 1})

/-- Preserve the original right-associated sum and all measured child costs. -/
def sumRun {C : Type*} (ops : RingProgram C) : List (Result C) → Result C
  | [] => zeroRun ops
  | x :: xs =>
    let tail := sumRun ops xs
    let out := addRun ops x.1 tail.1
    (out.1, (x.2.merge tail.2).merge (out.2.merge {cost := 1,entries := 1}))

theorem sumRun_erase {C : Type*} (ops : RingProgram C) (xs : List (Result C)) :
    erase (sumRun ops xs) = SqrtLog.RingProgram.sumRun ops (xs.map erase) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hv := congrArg Prod.fst ih
    have hc := congrArg Prod.snd ih
    simp only [erase] at hv hc
    simp only [sumRun,addRun,erase,Work.merge,List.map_cons,SqrtLog.RingProgram.sumRun]
    rw [hv,hc]
    congr 1
    omega

/-- Each product on the antidiagonal is actually computed by mulRun. -/
def convolutionRun {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) (k : Fin n) : Result C :=
  sumRun ops (List.ofFn fun i : Fin (k.val+1) =>
    mulRun ops (readCode ops a i.val) (readCode ops b (k.val-i.val)))

theorem convolutionRun_erase {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) (k : Fin n) :
    erase (convolutionRun ops a b k) = convolution ops a b k := by
  unfold convolutionRun convolution
  rw [sumRun_erase,List.map_ofFn]
  rfl

/-- Retain each measured coefficient result, then aggregate the receipts.
    The resulting function closes over stored coefficients, not producers. -/
def tabulateRun {C : Type*} {n : ℕ} (f : Fin n → Result C) : Result (Fin n → C) :=
  let stored := List.Vector.ofFn f
  (fun i => (stored.get i).1,
    stored.toList.foldl (fun acc x => acc.merge x.2) {cost := n,entries := n})

theorem foldCost {C : Type*} (xs : List (Result C)) (acc : Work) :
    (xs.foldl (fun a x => a.merge x.2) acc).cost =
      acc.cost + (xs.map fun x => x.2.cost).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Work.merge,List.map_cons,List.sum_cons]
    omega

theorem tabulateRun_erase {C : Type*} {n : ℕ} (f : Fin n → Result C) :
    erase (tabulateRun f) = SqrtLog.RingProgram.tabulateRun (fun i => erase (f i)) := by
  rw [SqrtLog.RingProgram.tabulateRun_eq]
  apply Prod.ext
  · funext i
    simp [erase,tabulateRun]
  · simp only [erase,tabulateRun,foldCost,List.Vector.toList_ofFn,
      List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    omega

/-- Actual dense truncated product: one stored coefficient result per k. -/
def truncMulRun {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) : Result (Fin n → C) :=
  tabulateRun (convolutionRun ops a b)

theorem truncMulRun_erase {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) :
    erase (truncMulRun ops a b) = (truncProgram ops n).mulRun a b := by
  unfold truncMulRun
  rw [tabulateRun_erase]
  change SqrtLog.RingProgram.tabulateRun _ =
    SqrtLog.RingProgram.tabulateRun (convolution ops a b)
  congr 1
  funext k
  exact convolutionRun_erase ops a b k

/-- The sum itself performs no scalar multiplication. All multiplication
    calls are inherited from its actual operands. -/
theorem sumRun_muls {C : Type*} (ops : RingProgram C) (xs : List (Result C)) :
    (sumRun ops xs).2.muls = (xs.map fun x => x.2.muls).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sumRun, addRun, Work.merge, ih]

theorem convolutionRun_muls {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) (k : Fin n) :
    (convolutionRun ops a b k).2.muls = k.val + 1 := by
  simp [convolutionRun, sumRun_muls, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, mulRun]

theorem foldMuls {C : Type*} (xs : List (Result C)) (acc : Work) :
    (xs.foldl (fun a x => a.merge x.2) acc).muls =
      acc.muls + (xs.map fun x => x.2.muls).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Work.merge, List.map_cons, List.sum_cons]
    omega

/-- This is the exact call count of the retained coefficient schedule, not
    a bound on the scalar-ring implementation's internal bit operations. -/
theorem truncMulRun_muls_sum {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) :
    (truncMulRun ops a b).2.muls = ∑ k : Fin n, (k.val + 1) := by
  simp [truncMulRun, tabulateRun, foldMuls, List.Vector.toList_ofFn,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, convolutionRun_muls]

private theorem triangular_twice (n : ℕ) :
    2 * (∑ k : Fin n, (k.val + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Nat.mul_add, ih]
    ring

theorem truncMulRun_muls {C : Type*} (ops : RingProgram C) {n : ℕ}
    (a b : Fin n → C) :
    (truncMulRun ops a b).2.muls = n * (n + 1) / 2 := by
  rw [truncMulRun_muls_sum]
  have h := triangular_twice n
  omega

/-- The actual prepared coefficient-ring product returns both its original
    cost receipt and additional measured arithmetic-call counts. -/
def modelTruncMulRun (t : ℕ) {d J : ℕ} (a : SqrtLog.RingModel.Data d)
    (M : SubexpPreparedQuartic.Modulus 3 t)
    (cache : SqrtLog.RingProgram.ScalarCache 3 t)
    (x y : Fin J → SqrtLog.RingProgram.Code (SqrtLog.RingProgram.ScalarCode 3 t) d) :=
  truncMulRun (SqrtLog.RingProgram.modelProgram t a M cache) x y

-- Synthetic exact ring-call checks. For three retained coefficients,
-- convolution visits 1+2+3=6 products and adds, with three zero seeds.
def natOps : RingProgram ℕ where
  zeroRun := (0,1)
  oneRun := (1,1)
  addRun a b := (a+b,2)
  mulRun a b := (a*b,3)
  negRun a := (a,1)

def fixture := truncMulRun natOps (fun i : Fin 3 => i.val+1) (fun i : Fin 3 => i.val+1)

example : List.ofFn fixture.1 = [1,4,10] := by decide
example : fixture.2.muls = 6 := by decide
example : fixture.2.adds = 6 := by decide
example : fixture.2.zeros = 3 := by decide
example : fixture.2.entries = 9 := by decide
example : fixture.2.cost = 42 := by decide

#print axioms sumRun_erase
#print axioms convolutionRun_erase
#print axioms tabulateRun_erase
#print axioms truncMulRun_erase
#print axioms sumRun_muls
#print axioms convolutionRun_muls
#print axioms truncMulRun_muls_sum
#print axioms truncMulRun_muls

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMeteredArithmetic
