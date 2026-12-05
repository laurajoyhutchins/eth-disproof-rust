import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram

/-!
# Constructive disjoint counting frontier

Use the original Appendix A priority and disjoint children. Only terminal
nodes invoke the lower-level counting callback. The semantic SAT.count
appears in proofs, never in the executable traversal. Refusal and exhausted
fuel are distinct from a count of zero.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ConstructiveDFS

open SAT DisjointBranch SparseCountProgram

variable {n : ℕ}

/-- A successful leaf score must denote the count of that terminal CNF.
    Nonterminal formulas are never passed to the callback. -/
def Sound (M : ℕ) (leaf : CNF (Fin n) → Option ℕ) : Prop :=
  ∀ F, SparsePriority.select F M = none → ∀ c, leaf F = some c → c = count F

def Complete (M : ℕ) (leaf : CNF (Fin n) → Option ℕ) : Prop :=
  ∀ F, SparsePriority.select F M = none → leaf F = some (count F)

/-- One original frontier step, with an explicit executable terminal service. -/
def stepRun (M : ℕ) (leaf : CNF (Fin n) → Option ℕ)
    (s : State n) : Option (State n) :=
  match s.pending with
  | [] => some s
  | node :: rest =>
    match SparsePriority.select node.formula M with
    | none => do
      let c ← leaf node.formula
      pure ⟨rest, s.total+c⟩
    | some (c,H) =>
      some ⟨⟨childA node.formula c H,node.depth+1⟩ ::
        ⟨childB node.formula c H,node.depth+1⟩ :: rest,s.total⟩

theorem stepRun_sound (M : ℕ) (leaf : CNF (Fin n) → Option ℕ)
    (hs : Sound M leaf) (s t : State n) (h : stepRun M leaf s = some t) :
    t = step M s := by
  rcases s with ⟨pending,total⟩
  cases pending with
  | nil => simpa [stepRun, step] using h.symm
  | cons node rest =>
    cases he : SparsePriority.select node.formula M with
    | none =>
      cases hc : leaf node.formula with
      | none => simp [stepRun, he, hc] at h
      | some c =>
        have hv := hs node.formula he c hc
        simpa [stepRun, step, he, hc, hv] using h.symm
    | some p =>
      rcases p with ⟨c,H⟩
      simpa [stepRun, step, he] using h.symm

theorem stepRun_complete (M : ℕ) (leaf : CNF (Fin n) → Option ℕ)
    (hc : Complete M leaf) (s : State n) :
    stepRun M leaf s = some (step M s) := by
  rcases s with ⟨pending,total⟩
  cases pending with
  | nil => rfl
  | cons node rest =>
    cases he : SparsePriority.select node.formula M with
    | none => simp [stepRun, step, he, hc node.formula he]
    | some p => rcases p with ⟨c,H⟩; simp [stepRun, step, he]

/-- The pending list is the original depth-first frontier, not a list of
    all completed leaves. Stop immediately at an empty frontier. -/
def runFuel (M : ℕ) (leaf : CNF (Fin n) → Option ℕ) :
    ℕ → State n → Option ℕ
  | 0, s => if s.pending.isEmpty then some s.total else none
  | fuel+1, s =>
    if s.pending.isEmpty then some s.total
    else do
      let t ← stepRun M leaf s
      runFuel M leaf fuel t

/-- Every successful run is correct, independently of the supplied fuel. -/
theorem runFuel_sound (M : ℕ) (leaf : CNF (Fin n) → Option ℕ)
    (hs : Sound M leaf) (fuel : ℕ) (s : State n) (c : ℕ)
    (h : runFuel M leaf fuel s = some c) : c = mass s := by
  induction fuel generalizing s with
  | zero =>
    cases hp : s.pending with
    | nil => simpa [runFuel, hp, mass] using h.symm
    | cons node rest => simp [runFuel, hp] at h
  | succ fuel ih =>
    cases hp : s.pending with
    | nil => simpa [runFuel, hp, mass] using h.symm
    | cons node rest =>
      cases ht : stepRun M leaf s with
      | none => simp [runFuel, hp, ht] at h
      | some t =>
        have hr : runFuel M leaf fuel t = some c := by
          simpa [runFuel, hp, ht] using h
        rw [ih t hr, stepRun_sound M leaf hs s t ht, mass_step]

/-- The original potential provides a conservative termination certificate.
    This is not the sharper asymptotic visit bound from Appendix A. -/
theorem runFuel_complete (M : ℕ) (hM : 2 ≤ M)
    (leaf : CNF (Fin n) → Option ℕ) (hc : Complete M leaf)
    (fuel : ℕ) (s : State n) (hf : potential s ≤ fuel) :
    runFuel M leaf fuel s = some (mass s) := by
  induction fuel generalizing s with
  | zero =>
    cases hp : s.pending with
    | nil => simp [runFuel, hp, mass]
    | cons node rest =>
      have hpos : 0 < 3 ^ SunflowerBranch.literalMass node.formula := by positivity
      simp only [potential, hp, List.map_cons, List.sum_cons] at hf
      omega
  | succ fuel ih =>
    cases hp : s.pending with
    | nil => simp [runFuel, hp, mass]
    | cons node rest =>
      have hne : s.pending ≠ [] := by simp [hp]
      have hlt := potential_step_lt M s hM hne
      have hb : potential (step M s) ≤ fuel := by omega
      simpa [runFuel, hp, stepRun_complete M leaf hc s, mass_step] using
        ih (step M s) hb

/-- Public bounded execution starts with the original normalized formula.
    The input's declared ambient variable dimension is never compacted. -/
def countRun (M fuel : ℕ) (leaf : CNF (Fin n) → Option ℕ)
    (F : CNF (Fin n)) : Option ℕ :=
  runFuel M leaf fuel (initial (normalize F))

theorem countRun_sound (M fuel : ℕ) (leaf : CNF (Fin n) → Option ℕ)
    (hs : Sound M leaf) (F : CNF (Fin n)) (c : ℕ)
    (h : countRun M fuel leaf F = some c) : c = count F := by
  have he := runFuel_sound M leaf hs fuel (initial (normalize F)) c h
  simpa [mass_initial, count_normalize] using he

theorem countRun_complete (M : ℕ) (hM : 2 ≤ M)
    (leaf : CNF (Fin n) → Option ℕ) (hc : Complete M leaf)
    (F : CNF (Fin n)) (fuel : ℕ)
    (hf : potential (initial (normalize F)) ≤ fuel) :
    countRun M fuel leaf F = some (count F) := by
  unfold countRun
  simpa [mass_initial, count_normalize] using
    runFuel_complete M hM leaf hc fuel (initial (normalize F)) hf

#print axioms stepRun_sound
#print axioms stepRun_complete
#print axioms runFuel_sound
#print axioms runFuel_complete
#print axioms countRun_sound
#print axioms countRun_complete

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ConstructiveDFS
