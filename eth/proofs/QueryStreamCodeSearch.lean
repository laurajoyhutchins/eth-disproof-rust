import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.SparseCodeProgram
import QueryStreamFiniteCursor

/-! Explicit finite sparse-code construction. Only one candidate is inspected
at a time; accepted graph and local matrices are returned with proofs. The
valid radix enumeration need not reproduce the physical invalid-digit visits.
No complexity or native instruction-trace claim is made. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamCodeSearch

open SqrtLog SparseCode CodeSearchProgram
open scoped BigOperators

/-- Search increasing ranks without constructing a list of candidates. -/
def firstRun (ok : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | k+1 =>
    match firstRun ok k with
    | some j => some j
    | none => if ok k then some k else none

theorem firstRun_sound (ok : ℕ → Bool) (k j : ℕ)
    (h : firstRun ok k = some j) : j < k ∧ ok j = true := by
  induction k generalizing j with
  | zero => simp [firstRun] at h
  | succ k ih =>
    cases he : firstRun ok k with
    | none =>
      cases hb : ok k <;> simp [firstRun, he, hb] at h
      subst j
      exact ⟨Nat.lt_succ_self _, hb⟩
    | some i =>
      have hi := ih (j := i) he
      have hj : i = j := by simpa [firstRun, he] using h
      subst j
      exact ⟨Nat.lt.step hi.1, hi.2⟩

theorem firstRun_complete (ok : ℕ → Bool) (k : ℕ)
    (h : ∃ j < k, ok j = true) : ∃ j, firstRun ok k = some j := by
  induction k with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ k ih =>
    obtain ⟨j,hj,hb⟩ := h
    by_cases hj' : j < k
    · obtain ⟨i,hi⟩ := ih ⟨j,hj',hb⟩
      exact ⟨i, by simp [firstRun, hi]⟩
    · have he : j = k := by omega
      subst j
      cases hh : firstRun ok k with
      | none => exact ⟨k, by simp [firstRun, hh, hb]⟩
      | some i => exact ⟨i, by simp [firstRun, hh]⟩

def localVectorEquiv (D : ℕ) : Fin (3^D) ≃ (Fin D → F3) :=
  (finFunctionFinEquiv : (Fin D → Fin 3) ≃ Fin (3^D)).symm.trans
    (Equiv.piCongrRight fun _ => (ZMod.finEquiv 3).toEquiv)

def graphEquiv (D r : ℕ) : Fin ((2^r)^D) ≃ (Fin D → Cayley.Cube r) :=
  (finFunctionFinEquiv : (Fin D → Fin (2^r)) ≃ Fin ((2^r)^D)).symm.trans
    (Equiv.piCongrRight fun _ => WalshExistence.cubeEquiv r)

def localEquiv (t D : ℕ) : Fin ((3^D)^t) ≃ (Fin t → Fin D → F3) :=
  (finFunctionFinEquiv : (Fin t → Fin (3^D)) ≃ Fin ((3^D)^t)).symm.trans
    (Equiv.piCongrRight fun _ => localVectorEquiv D)

def graphOK {D r : ℕ} (s : Fin D → Cayley.Cube r) (q : ℕ) : Bool :=
  decide (∀ a : Fin (2^r),
    ¬ graphWordRejects s (WalshExistence.cubeEquiv r a) q)

def localOK {t D : ℕ} (Q : Fin t → Fin D → F3) (d : ℕ) : Bool :=
  decide (∀ a : Fin (3^D), ¬ wordRejects Q (localVectorEquiv D a) d)

theorem graphOK_iff {D r : ℕ} (s : Fin D → Cayley.Cube r) (q : ℕ) :
    graphOK s q = true ↔ WalshExistence.Good q s := by
  rw [graphOK, decide_eq_true_eq, ← CodeChecks.no_graph_rejection_iff]
  constructor
  · intro h a
    exact (WalshExistence.cubeEquiv r).apply_symm_apply a ▸
      h ((WalshExistence.cubeEquiv r).symm a)
  · intro h a
    exact h _

theorem localOK_iff {t D : ℕ} (Q : Fin t → Fin D → F3) (d : ℕ) :
    localOK Q d = true ↔ HasDistance Q d := by
  rw [localOK, decide_eq_true_eq, ← CodeChecks.no_local_rejection_iff]
  constructor
  · intro h a
    exact (localVectorEquiv D).apply_symm_apply a ▸ h ((localVectorEquiv D).symm a)
  · intro h a
    exact h _

/-- Exact result correspondence to the previously qualified rank search. -/
theorem cursor_eq_firstRun (ok : ℕ → Bool) (N : ℕ) :
    (QueryStreamFiniteCursor.run ok N).1 = firstRun ok N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [QueryStreamFiniteCursor.run_succ, ih, firstRun]
    rfl

/-- Count predicate calls, including the final explicit candidate check.
    The original decoder, order and acceptance predicate are unchanged. -/
def searchMeteredRun {A : Type*} {N : ℕ} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) : Option {a : A // ok a = true} × ℕ :=
  let test := fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)
  let out := QueryStreamFiniteCursor.run test N
  match out.1 with
  | none => (none,out.2)
  | some j =>
    let a := e ⟨j % N, Nat.mod_lt _ hN⟩
    if ha : ok a = true then (some ⟨a,ha⟩,out.2+1) else (none,out.2+1)

theorem searchMeteredRun_bound {A : Type*} {N : ℕ} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) :
    (searchMeteredRun e ok hN).2 ≤ N+1 := by
  have hb := QueryStreamFiniteCursor.run_bound
    (fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)) N
  unfold searchMeteredRun
  dsimp only
  split
  · omega
  · split <;> omega

/-- Return the actual accepted finite candidate, not a chosen witness. -/
def searchRun {A : Type*} {N : ℕ} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) : Option {a : A // ok a = true} :=
  let test := fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)
  match firstRun test N with
  | none => none
  | some j =>
    let a := e ⟨j % N, Nat.mod_lt _ hN⟩
    if ha : ok a = true then some ⟨a, ha⟩ else none

theorem searchMeteredRun_eq {A : Type*} {N : ℕ} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) :
    (searchMeteredRun e ok hN).1 = searchRun e ok hN := by
  unfold searchMeteredRun searchRun
  dsimp only
  rw [cursor_eq_firstRun]
  split <;> try rfl
  split <;> rfl

theorem searchRun_complete {A : Type*} {N : ℕ} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) (h : ∃ a, ok a = true) :
    ∃ out, searchRun e ok hN = some out := by
  obtain ⟨a,ha⟩ := h
  let i := e.symm a
  let test := fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)
  have ht : test i.val = true := by
    simpa [test, i, Nat.mod_eq_of_lt i.isLt] using ha
  obtain ⟨j,hj⟩ := firstRun_complete test N ⟨i.val,i.isLt,ht⟩
  have hgood : ok (e ⟨j % N, Nat.mod_lt _ hN⟩) = true :=
    (firstRun_sound test N j hj).2
  refine ⟨⟨e ⟨j % N, Nat.mod_lt _ hN⟩, hgood⟩, ?_⟩
  have hj' : firstRun (fun k => ok (e ⟨k % N, Nat.mod_lt _ hN⟩)) N = some j := hj
  simp only [searchRun, hj', dif_pos hgood]

structure InitialCode (m B : ℕ) where
  shifts : Fin (degree m B) → Cayley.Cube (dimension m B)
  matrix : CheckMatrix (Fin (localRows m B)) (Fin (degree m B))
  graphGood : WalshExistence.Good (gapDenom m B) shifts
  localGood : HasDistance matrix (degree m B / (100 * B * logSize m) + 1)

def initialCodeRun (m B : ℕ) : Option (InitialCode m B) := do
  let g ← searchRun (graphEquiv (degree m B) (dimension m B))
    (fun s => graphOK s (gapDenom m B)) (by positivity)
  let q ← searchRun (localEquiv (localRows m B) (degree m B))
    (fun Q => localOK Q (degree m B / (100 * B * logSize m) + 1)) (by positivity)
  pure ⟨g.val,q.val,(graphOK_iff _ _).mp g.property,(localOK_iff _ _).mp q.property⟩

/-- Use the tail cursor in both code searches and retain their receipts. -/
def initialCodeMeteredRun (m B : ℕ) : Option (InitialCode m B) × ℕ :=
  let g := searchMeteredRun (graphEquiv (degree m B) (dimension m B))
    (fun s => graphOK s (gapDenom m B)) (by positivity)
  match g.1 with
  | none => (none,g.2)
  | some a =>
    let q := searchMeteredRun (localEquiv (localRows m B) (degree m B))
      (fun Q => localOK Q (degree m B / (100 * B * logSize m) + 1)) (by positivity)
    match q.1 with
    | none => (none,g.2+q.2)
    | some b => (some ⟨a.val,b.val,(graphOK_iff _ _).mp a.property,
        (localOK_iff _ _).mp b.property⟩,g.2+q.2)

theorem initialCodeMeteredRun_eq (m B : ℕ) :
    (initialCodeMeteredRun m B).1 = initialCodeRun m B := by
  unfold initialCodeMeteredRun initialCodeRun
  dsimp only
  rw [searchMeteredRun_eq]
  split <;> rename_i hg
  · simp [hg]
  · rw [searchMeteredRun_eq]
    split <;> rename_i hq <;> simp [hg,hq]

theorem initialCodeRun_complete {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    ∃ c, initialCodeRun m B = some c := by
  obtain ⟨⟨g,hg⟩,⟨q,hq⟩⟩ := SparseCodeProgram.candidates_exist hm hB
  obtain ⟨g',he⟩ := searchRun_complete (graphEquiv (degree m B) (dimension m B))
    (fun s => graphOK s (gapDenom m B)) (by positivity)
    ⟨g,(graphOK_iff _ _).mpr hg⟩
  obtain ⟨q',hf⟩ := searchRun_complete (localEquiv (localRows m B) (degree m B))
    (fun Q => localOK Q (degree m B / (100 * B * logSize m) + 1)) (by positivity)
    ⟨q,(localOK_iff _ _).mpr hq⟩
  simp [initialCodeRun, he, hf]

example : firstRun (fun i => i == 2) 5 = some 2 := by decide
example : firstRun (fun _ => false) 3 = none := by decide
example : firstRun (fun _ => true) 0 = none := by decide

#print axioms firstRun_sound
#print axioms firstRun_complete
#print axioms graphOK_iff
#print axioms localOK_iff
#print axioms searchRun_complete
#print axioms initialCodeRun_complete
#print axioms cursor_eq_firstRun
#print axioms searchMeteredRun_bound
#print axioms searchMeteredRun_eq
#print axioms initialCodeMeteredRun_eq

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamCodeSearch
