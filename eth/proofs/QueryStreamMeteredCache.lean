import QueryStreamPreparedNode

/-! Count the comparisons actually performed by the sparse source-row lookup.
The table and fallback are those of PreparedNode, not a replacement hash table.
A miss pays for the original producer exactly once at this logical call boundary.
This does not meter key-comparison bit costs, allocation or producer internals. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMeteredCache

open OAI SqrtLog SubexpLiftRing SubexpQuarticRing
open LayoutProgram LeafProgram QueryStreamConstructiveLeaf QueryStreamPreparedNode

structure Receipt where
  comparisons : ℕ
  hits : ℕ
  misses : ℕ
  deriving DecidableEq, Repr

def lookupMetered {K V : Type*} [DecidableEq K] (key : K) :
    List (K × V) → Option V × ℕ
  | [] => (none,0)
  | (k,v) :: rest =>
    if key = k then (some v,1)
    else
      let out := lookupMetered key rest
      (out.1,out.2+1)

theorem lookupMetered_erase {K V : Type*} [DecidableEq K] (key : K)
    (table : List (K × V)) :
    (lookupMetered key table).1 = lookupRun key table := by
  induction table with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    by_cases h : key = k <;> simp [lookupMetered, lookupRun, h, ih]

theorem lookupMetered_bound {K V : Type*} [DecidableEq K] (key : K)
    (table : List (K × V)) :
    (lookupMetered key table).2 ≤ table.length := by
  induction table with
  | nil => simp [lookupMetered]
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    by_cases h : key = k
    · simp [lookupMetered,h]
    · simp only [lookupMetered, if_neg h, List.length_cons]
      omega

theorem lookupMetered_miss {K V : Type*} [DecidableEq K] (key : K)
    (table : List (K × V)) (h : (lookupMetered key table).1 = none) :
    (lookupMetered key table).2 = table.length := by
  induction table with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    by_cases hk : key = k
    · simp [lookupMetered,hk] at h
    · simp only [lookupMetered, if_neg hk, List.length_cons] at h ⊢
      rw [ih h]

def getMetered {K V : Type*} [DecidableEq K] (compute : K → V)
    (table : List (K × V)) (key : K) : V × Receipt :=
  let found := lookupMetered key table
  match found.1 with
  | some v => (v,⟨found.2,1,0⟩)
  | none => (compute key,⟨found.2,0,1⟩)

theorem getMetered_erase {K V : Type*} [DecidableEq K] (compute : K → V)
    (table : List (K × V)) (key : K) :
    (getMetered compute table key).1 = getRun compute table key := by
  have h := lookupMetered_erase key table
  unfold getMetered getRun
  rw [← h]
  cases (lookupMetered key table).1 <;> rfl

theorem getMetered_one {K V : Type*} [DecidableEq K] (compute : K → V)
    (table : List (K × V)) (key : K) :
    (getMetered compute table key).2.hits +
      (getMetered compute table key).2.misses = 1 := by
  unfold getMetered
  dsimp only
  cases (lookupMetered key table).1 <;> rfl

theorem getMetered_bound {K V : Type*} [DecidableEq K] (compute : K → V)
    (table : List (K × V)) (key : K) :
    (getMetered compute table key).2.comparisons ≤ table.length := by
  have h := lookupMetered_bound key table
  unfold getMetered
  dsimp only
  cases (lookupMetered key table).1 <;> exact h

section Node

variable {r Q n d : ℕ} {q : Factor.Spec r Q n d}

def rowRun (p : PreparedNode q) (f j : ℕ) : RowBundle q × Receipt :=
  getMetered (bundleRun q) p.rows (f,j)

theorem rowRun_erase (p : PreparedNode q) (f j : ℕ) :
    (rowRun p f j).1 = p.rowRun f j :=
  getMetered_erase (bundleRun q) p.rows (f,j)

theorem rowRun_bound (p : PreparedNode q) (f j : ℕ) :
    (rowRun p f j).2.comparisons ≤ (rowKeys q).length := by
  rw [← p.rowBundleCount]
  exact getMetered_bound (bundleRun q) p.rows (f,j)

def pairedRun (p : PreparedNode q) (f j : ℕ) (x : Fin n → Bool) :=
  let stored := rowRun p f j
  (List.ofFn fun owner : Fin n => (stored.1.get owner,x owner),stored.2)

theorem pairedRun_erase (p : PreparedNode q) (f j : ℕ) (x : Fin n → Bool) :
    (pairedRun p f j x).1 = p.pairedRun f j x := by
  unfold pairedRun PreparedNode.pairedRun
  rw [rowRun_erase]

end Node

example : lookupMetered (1 : ℕ) [(1,11),(2,12)] = (some 11,1) := by decide
example : lookupMetered (2 : ℕ) [(1,11),(2,12)] = (some 12,2) := by decide
example : lookupMetered (3 : ℕ) [(1,11),(2,12)] = (none,2) := by decide
example : (getMetered (fun x : ℕ => x+10) [(1,11),(2,12)] 3).2 =
    ⟨2,0,1⟩ := by decide
example : (getMetered (fun x : ℕ => x+10) [(1,11),(2,12)] 1).2 =
    ⟨1,1,0⟩ := by decide

#print axioms lookupMetered_erase
#print axioms lookupMetered_bound
#print axioms lookupMetered_miss
#print axioms getMetered_erase
#print axioms getMetered_one
#print axioms getMetered_bound
#print axioms rowRun_erase
#print axioms rowRun_bound
#print axioms pairedRun_erase

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamMeteredCache
