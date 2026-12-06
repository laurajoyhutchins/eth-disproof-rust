import Lean

/-! A standalone finite-rank cursor. Every visited rank is tested once,
including a successful rank; no pending recursive search stack is required
at the source level. Receipts count predicate calls, not bit operations. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFiniteCursor

def scan (ok : Nat → Bool) : Nat → Nat → Nat → Option Nat × Nat
  | 0, _, visits => (none, visits)
  | k+1, i, visits =>
    if ok i then (some i, visits+1)
    else scan ok k (i+1) (visits+1)

theorem scan_append (ok : Nat → Bool) (k i visits : Nat) :
    scan ok (k+1) i visits =
      match scan ok k i visits with
      | (some j,c) => (some j,c)
      | (none,c) => if ok (i+k) then (some (i+k),c+1) else (none,c+1) := by
  induction k generalizing i visits with
  | zero => simp [scan]
  | succ k ih =>
    cases h : ok i with
    | true => simp [scan,h]
    | false =>
      have step (m : Nat) : scan ok (m+1) i visits = scan ok m (i+1) (visits+1) := by
        rw [scan]
        simp [h]
      rw [step (k+1), step k, ih]
      have he : i+1+k = i+(k+1) := by omega
      rw [he]

theorem scan_spec (ok : Nat → Bool) (k i visits : Nat) :
    match scan ok k i visits with
    | (none, c) => c = visits+k ∧ ∀ j, i ≤ j → j < i+k → ok j = false
    | (some j, c) => i ≤ j ∧ j < i+k ∧ ok j = true ∧
        (∀ l, i ≤ l → l < j → ok l = false) ∧ c = visits+(j-i)+1 := by
  induction k generalizing i visits with
  | zero => simp [scan]; intro j hj hlt; omega
  | succ k ih =>
    cases h : ok i with
    | true =>
      simp only [scan, h, ite_true]
      refine ⟨Nat.le_refl _, by omega, trivial, ?_, by omega⟩
      intro l hl hu
      omega
    | false =>
      simp only [scan, h, Bool.false_eq_true, ite_false]
      have hr := ih (i+1) (visits+1)
      cases e : scan ok k (i+1) (visits+1) with
      | mk out c =>
        cases out with
        | none =>
          rw [e] at hr
          refine ⟨by omega, ?_⟩
          intro j hlo hhi
          by_cases hj : j = i
          · simpa [hj] using h
          · exact hr.2 j (by omega) (by omega)
        | some j =>
          rw [e] at hr
          refine ⟨by omega, by omega, hr.2.2.1, ?_, by omega⟩
          intro l hlo hhi
          by_cases hl : l = i
          · simpa [hl] using h
          · exact hr.2.2.2.1 l (by omega) hhi

def run (ok : Nat → Bool) (N : Nat) : Option Nat × Nat := scan ok N 0 0

theorem run_succ (ok : Nat → Bool) (N : Nat) :
    (run ok (N+1)).1 =
      match (run ok N).1 with
      | some j => some j
      | none => if ok N then some N else none := by
  unfold run
  rw [scan_append]
  cases e : scan ok N 0 0 with
  | mk out c =>
    cases out with
    | none => cases h : ok N <;> simp [Nat.zero_add,h]
    | some j => rfl

theorem run_bound (ok : Nat → Bool) (N : Nat) : (run ok N).2 ≤ N := by
  have h := scan_spec ok N 0 0
  unfold run
  cases e : scan ok N 0 0 with
  | mk out c =>
    cases out <;> rw [e] at h <;> simp only at h ⊢ <;> omega

theorem run_complete (ok : Nat → Bool) (N : Nat)
    (h : ∃ j, j < N ∧ ok j = true) : ∃ j, (run ok N).1 = some j := by
  have hs := scan_spec ok N 0 0
  unfold run
  cases e : scan ok N 0 0 with
  | mk out c =>
    cases out with
    | none =>
      rw [e] at hs
      obtain ⟨j,hj,ht⟩ := h
      have hf := hs.2 j (by omega) (by omega)
      rw [ht] at hf
      contradiction
    | some j => exact ⟨j,rfl⟩

theorem run_sound (ok : Nat → Bool) (N j : Nat) (h : (run ok N).1 = some j) :
    j < N ∧ ok j = true := by
  have hs := scan_spec ok N 0 0
  unfold run at h
  cases e : scan ok N 0 0 with
  | mk out c =>
    rw [e] at hs h
    simp only at h
    subst out
    exact ⟨by omega,hs.2.2.1⟩

example : run (fun i => i == 2) 5 = (some 2,3) := by decide
example : run (fun _ => false) 4 = (none,4) := by decide
example : run (fun _ => true) 0 = (none,0) := by decide
example : run (fun _ => true) 1000000 = (some 0,1) := by decide

#print axioms scan_append
#print axioms run_succ
#print axioms scan_spec
#print axioms run_bound
#print axioms run_complete
#print axioms run_sound

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFiniteCursor
