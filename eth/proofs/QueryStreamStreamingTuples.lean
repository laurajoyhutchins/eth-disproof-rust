import QueryStreamStreamingCursors
import QueryStreamConstructiveSignatures

/-! Cursor-based encoded tuple accumulation. Only a prefix of representative
ranks and an accumulator per active head are retained at source level.
There is no list of child results or finite collection of candidate ranks.
Equality is against the qualified original mathematical traversal. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamStreamingTuples

open scoped BigOperators
open SignatureTupleDFS SignatureTupleTraversal
open QueryStreamStreaming

set_option maxHeartbeats 2000000

variable {N : ℕ → ℕ} {κ : ℕ → Type*}
variable [∀ d, DecidableEq (κ d)]

/-- Cache the current full key and examine only preceding ranks. -/
def freshRun (key : (d : ℕ) → Fin (N d) → κ d)
    (depth : ℕ) (i : Fin (N depth)) : Bool :=
  let target := key depth i
  decide (firstMatch (fun j => if hj : j < N depth then
    decide (key depth ⟨j,hj⟩ = target) else false) i.val 0 = none)

theorem freshRun_iff (key : (d : ℕ) → Fin (N d) → κ d)
    (depth : ℕ) (i : Fin (N depth)) :
    freshRun key depth i = true ↔
      ∀ j : Fin (N depth), j < i → key depth j ≠ key depth i := by
  unfold freshRun
  rw [decide_eq_true_eq, firstMatch_none_iff]
  constructor
  · intro h j hj
    have he := h j.val (Nat.zero_le _) (by simpa using hj)
    simpa only [dif_pos j.isLt, decide_eq_false_iff_not] using he
  · intro h j _ hj
    have hj' : j < N depth := Nat.lt_trans (by simpa using hj) i.isLt
    simp only [dif_pos hj', decide_eq_false_iff_not]
    exact h ⟨j,hj'⟩ (by simpa using hj)

section Accumulation

variable {C M : Type*} [AddCommMonoid M]

/-- Add each encoded result as it is generated. -/
def sumCodes (zero : C) (add : C → C → C) (f : ℕ → C) (k : ℕ) : C :=
  cursor (fun i acc => add acc (f i)) k 0 zero

theorem sumCodes_decode (zero : C) (add : C → C → C) (decode : C → M)
    (hz : decode zero = 0) (ha : ∀ a b, decode (add a b) = decode a + decode b)
    (f : ℕ → C) (k : ℕ) :
    decode (sumCodes zero add f k) = ∑ i ∈ Finset.range k, decode (f i) := by
  induction k with
  | zero => simpa [sumCodes, cursor] using hz
  | succ k ih =>
    unfold sumCodes at *
    rw [cursor_append, ha, ih, Nat.zero_add, Finset.sum_range_succ]

/-- Fin-indexed producer is called once per rank, without a rank list. -/
def sumFinCodes (zero : C) (add : C → C → C) {n : ℕ}
    (f : Fin n → C) : C :=
  sumCodes zero add (fun i => if hi : i < n then f ⟨i,hi⟩ else zero) n

theorem sumFinCodes_decode (zero : C) (add : C → C → C) (decode : C → M)
    (hz : decode zero = 0) (ha : ∀ a b, decode (add a b) = decode a + decode b)
    {n : ℕ} (f : Fin n → C) :
    decode (sumFinCodes zero add f) = ∑ i, decode (f i) := by
  unfold sumFinCodes
  rw [sumCodes_decode zero add decode hz ha, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dif_pos i.isLt]

/-- Structural recursion is on the number of heads, not the number of
    ranks. Within each head the loop is tail-position cursor recursion. -/
def streamSubtree (key : (d : ℕ) → Fin (N d) → κ d) (levels : ℕ)
    (zero : C) (add : C → C → C)
    (leaf : Prefix (Representatives key) levels → C) :
    (remaining depth : ℕ) → depth + remaining = levels →
      Prefix (Representatives key) depth → C := by
  intro remaining
  induction remaining with
  | zero =>
    intro depth h ancestors
    have he : depth = levels := by omega
    exact leaf (he ▸ ancestors)
  | succ remaining ih =>
    intro depth h ancestors
    exact sumFinCodes zero add (fun i : Fin (N depth) =>
      if hf : freshRun key depth i = true then
        ih (depth+1) (by omega)
          (Fin.snoc ancestors ⟨i,(freshRun_iff key depth i).mp hf⟩)
      else zero)

theorem streamSubtree_decode (key : (d : ℕ) → Fin (N d) → κ d) (levels : ℕ)
    (zero : C) (add : C → C → C) (decode : C → M)
    (hz : decode zero = 0) (ha : ∀ a b, decode (add a b) = decode a + decode b)
    (leaf : Prefix (Representatives key) levels → C)
    (remaining depth : ℕ) (h : depth + remaining = levels)
    (ancestors : Prefix (Representatives key) depth) :
    decode (streamSubtree key levels zero add leaf remaining depth h ancestors) =
      QueryStreamConstructiveSignatures.subtreeTotal key levels
        (callbackWeight key levels (fun a => decode (leaf a))) remaining depth h ancestors := by
  induction remaining generalizing depth with
  | zero =>
    have he : depth = levels := by omega
    subst depth
    rfl
  | succ remaining ih =>
    simp only [← Nat.succ_eq_add_one]
    dsimp [streamSubtree, QueryStreamConstructiveSignatures.subtreeTotal,
      Nat.recAux, callbackWeight]
    rw [sumFinCodes_decode zero add decode hz ha]
    simp only [Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hf : freshRun key depth i = true
    · have hr := (freshRun_iff key depth i).mp hf
      simp only [dif_pos hf, dif_pos hr]
      exact ih (depth+1) (by omega) (Fin.snoc ancestors ⟨i,hr⟩)
    · have hr : ¬ (∀ j : Fin (N depth), j < i → key depth j ≠ key depth i) :=
        fun hrep => hf ((freshRun_iff key depth i).mpr hrep)
      simp only [dif_neg hf, dif_neg hr, hz]

def streamTupleRun (key : (d : ℕ) → Fin (N d) → κ d) (levels : ℕ)
    (zero : C) (add : C → C → C)
    (leaf : Prefix (Representatives key) levels → C) : C :=
  streamSubtree key levels zero add leaf levels 0 (by omega) (fun i => Fin.elim0 i)

theorem streamTupleRun_decode (key : (d : ℕ) → Fin (N d) → κ d) (levels : ℕ)
    (zero : C) (add : C → C → C) (decode : C → M)
    (hz : decode zero = 0) (ha : ∀ a b, decode (add a b) = decode a + decode b)
    (leaf : Prefix (Representatives key) levels → C) :
    decode (streamTupleRun key levels zero add leaf) =
      ∑ ancestors : Prefix (Representatives key) levels, decode (leaf ancestors) :=
  (streamSubtree_decode key levels zero add decode hz ha leaf levels 0
    (by omega) (fun i => Fin.elim0 i)).trans
      (QueryStreamConstructiveSignatures.runTotal_callbackWeight key levels
        (fun a => decode (leaf a)))

end Accumulation

def collisionKey (_ : ℕ) (i : Fin 4) : ℕ := i.val % 2
def distinctKey (_ : ℕ) (i : Fin 4) : ℕ := i.val
def emptyKey (_ : ℕ) (i : Fin 0) : ℕ := i.val

example : freshRun collisionKey 0 0 = true := by decide
example : freshRun collisionKey 0 2 = false := by decide
example : streamTupleRun collisionKey 0 (0 : ℕ) (·+·) (fun _ => 3) = 3 := by decide
example : streamTupleRun collisionKey 2 (0 : ℕ) (·+·) (fun _ => 3) = 12 := by decide
example : streamTupleRun distinctKey 2 (0 : ℕ) (·+·) (fun _ => 1) = 16 := by decide
example : streamTupleRun emptyKey 1 (0 : ℕ) (·+·) (fun _ => 1) = 0 := by decide

#print axioms freshRun_iff
#print axioms sumCodes_decode
#print axioms sumFinCodes_decode
#print axioms streamSubtree_decode
#print axioms streamTupleRun_decode

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamStreamingTuples
