import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HashCandidates
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.HashGreedy

/-!
# Constructive greedy hash selection with explicit score refusal

Retain the original binary candidate order, normalization, strict argmin
and round cap. The numerical score is an explicit lower-level query
callback, not a recursive invocation of the outer SAT algorithm. A missing
score aborts selection instead of being interpreted as zero.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveHash

open SqrtLog HashFamily HashSelect

def visitCount (m depth : ℕ) : ℕ :=
  2 ^ HashCandidates.payloadWidth m depth

theorem visitCount_pos (m depth : ℕ) : 0 < visitCount m depth := by
  unfold visitCount
  positivity

/-- Preserve the actual normalized payload, including repeated candidates. -/
def candidateRun (m depth j : ℕ) : List Bool :=
  HashCandidates.normalize m depth
    (HashCandidates.payload m depth
      ⟨j % visitCount m depth, Nat.mod_lt _ (visitCount_pos m depth)⟩)

def lastRank (m depth : ℕ) : ℕ := visitCount m depth - 1

theorem candidateRun_covers {m depth : ℕ} (h : Candidate m depth) :
    ∃ j ≤ lastRank m depth,
      candidateRun m depth j = HashFamilyPayload.encode (HashCandidates.digitWidth m) h := by
  obtain ⟨i, hi⟩ := HashCandidates.normalized_covers_candidate h
  have hb : i.val < visitCount m depth := i.isLt
  refine ⟨i.val, ?_, ?_⟩
  · unfold lastRank
    omega
  · simpa [candidateRun, Nat.mod_eq_of_lt hb] using hi

theorem visitCount_le {m : ℕ} (hm : 0 < m) (depth : ℕ) :
    visitCount m depth ≤ ((3*m)^depth)^2 :=
  HashCandidates.candidate_count_le_square hm depth

/-- Every successful candidate is decoded by the original row assembler. -/
def rowRun (m depth j : ℕ) : Fin m → ZMod 3 :=
  HashFamilyPayload.decodeVariableRow m (HashCandidates.digitWidth m)
    (candidateRun m depth j)

theorem rowRun_covers {m depth : ℕ} (hm : 0 < m) (h : Candidate m depth) :
    ∃ j ≤ lastRank m depth, rowRun m depth j = HashFamily.row h := by
  obtain ⟨j, hj, he⟩ := candidateRun_covers h
  refine ⟨j, hj, ?_⟩
  unfold rowRun
  rw [he]
  exact HashFamilyPayload.decodeVariableRow_encode hm
    (HashCandidates.digitWidth_sufficient m) h

section Checked

variable {R : Type*}

/-- Unlike a defaulted score, none prevents the candidate from winning. -/
def scanRun (evaluate : R → Option ℕ) (candidate : ℕ → R) :
    ℕ → Option (R × ℕ)
  | 0 => do
      let score ← evaluate (candidate 0)
      pure (candidate 0, score)
  | t+1 => do
      let best ← scanRun evaluate candidate t
      let score ← evaluate (candidate (t+1))
      pure (HashGreedy.update best (candidate (t+1)) score)

/-- Earlier candidates win ties, exactly as in the original strict argmin. -/
theorem scanRun_eq (evaluate : R → Option ℕ) (total : R → ℕ)
    (candidate : ℕ → R) (t : ℕ)
    (h : ∀ j ≤ t, evaluate (candidate j) = some (total (candidate j))) :
    scanRun evaluate candidate t = some (HashGreedy.scan total candidate t) := by
  induction t with
  | zero => simp [scanRun, HashGreedy.scan, h 0 (by omega)]
  | succ t ih =>
    simp [scanRun, HashGreedy.scan, ih (fun j hj => h j (by omega)), h (t+1) (by omega)]

/-- Use exactly the original prepended history and round order. -/
def historyRun (evaluate : List R → Option ℕ) (candidate : ℕ → R)
    (last : ℕ) (initial : List R) : ℕ → Option (List R)
  | 0 => some initial
  | t+1 => do
      let rows ← historyRun evaluate candidate last initial t
      let best ← scanRun (fun r => evaluate (r :: rows)) candidate last
      pure (best.1 :: rows)

/-- Successful exact callbacks refine the original greedy history.
    This premise is sufficient, not a claim that scores already exist. -/
theorem historyRun_eq (evaluate : List R → Option ℕ) (total : List R → ℕ)
    (candidate : ℕ → R) (last : ℕ) (initial : List R) (rounds : ℕ)
    (h : ∀ t < rounds, ∀ j ≤ last,
      evaluate (candidate j :: HashGreedy.history total candidate last initial t) =
      some (total (candidate j :: HashGreedy.history total candidate last initial t))) :
    historyRun evaluate candidate last initial rounds =
      some (HashGreedy.history total candidate last initial rounds) := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    have hp := ih (fun u hu j hj => h u (by omega) j hj)
    have hs := scanRun_eq
      (fun r => evaluate (r :: HashGreedy.history total candidate last initial t))
      (fun r => total (r :: HashGreedy.history total candidate last initial t))
      candidate last (h t (by omega))
    simp [historyRun, HashGreedy.history, hp, hs]

end Checked

/-- Original round cap with no call to a whole-formula countSAT. The score
    must be supplied by the lower-level marked/conditioned query engine. -/
def selectRun (n m depth : ℕ) (score : List (List Bool) → Option ℕ) :
    Option (List (List Bool)) :=
  if m = 0 then none
  else historyRun score (candidateRun m depth) (lastRank m depth) [] (loopCap n m)

theorem selectRun_eq {n m depth : ℕ} (hm : 0 < m)
    (score : List (List Bool) → Option ℕ) (total : List (List Bool) → ℕ)
    (h : ∀ t < loopCap n m, ∀ j ≤ lastRank m depth,
      score (candidateRun m depth j ::
        HashGreedy.history total (candidateRun m depth) (lastRank m depth) [] t) =
      some (total (candidateRun m depth j ::
        HashGreedy.history total (candidateRun m depth) (lastRank m depth) [] t))) :
    selectRun n m depth score =
      some (HashGreedy.history total (candidateRun m depth)
        (lastRank m depth) [] (loopCap n m)) := by
  simp only [selectRun, if_neg (Nat.ne_of_gt hm)]
  exact historyRun_eq score total _ _ [] _ h

/-- Exact scores and original family coverage imply zero final violation mass.
    The caller still must prove the score and coverage premises for its CNF. -/
theorem selectRun_zero {X : Type*} [Fintype X] {n m depth c : ℕ} (hm : 0 < m)
    (rowAccept : List Bool → X → Bool) (weight : X → ℕ)
    (score : List (List Bool) → Option ℕ) (family : Fin (c+1) → List Bool)
    (hx : Fintype.card X ≤ 2^n) (hw : ∀ x, weight x ≤ m)
    (hsound : ∀ t < loopCap n m, ∀ j ≤ lastRank m depth,
      score (candidateRun m depth j :: HashGreedy.history
        (mass rowAccept weight) (candidateRun m depth) (lastRank m depth) [] t) =
      some (mass rowAccept weight (candidateRun m depth j :: HashGreedy.history
        (mass rowAccept weight) (candidateRun m depth) (lastRank m depth) [] t)))
    (hcover : ∀ i, ∃ j ≤ lastRank m depth, candidateRun m depth j = family i)
    (hcoverage : ∀ x, accepts rowAccept [] x = true → 0 < weight x →
      3 * survivingCandidates rowAccept family x ≤ 2*(c+1)) :
    ∃ rows, selectRun n m depth score = some rows ∧ mass rowAccept weight rows = 0 := by
  refine ⟨_, selectRun_eq hm score (mass rowAccept weight) hsound, ?_⟩
  exact HashGreedy.history_mass_zero rowAccept weight (mass rowAccept weight)
    (candidateRun m depth) (lastRank m depth) family [] n m hx hw
    (fun _ _ _ _ => rfl) hcover hcoverage

example : scanRun (fun (_ : ℕ) => some 7) id 3 = some (0, 7) := by decide
example : scanRun (fun j : ℕ => if j = 2 then none else some j) id 3 = none := by decide
example : historyRun (fun (_ : List ℕ) => none) id 2 [] 1 = none := by decide
example : selectRun 1 0 1 (fun _ => some 0) = none := by decide

#print axioms candidateRun_covers
#print axioms rowRun_covers
#print axioms scanRun_eq
#print axioms historyRun_eq
#print axioms selectRun_eq
#print axioms selectRun_zero

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamConstructiveHash
