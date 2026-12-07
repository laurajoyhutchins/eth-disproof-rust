import GirEmbedding

/-! Integer linear operators for the occupied-copy RIR. -/
namespace GIR.Linear
open GIR.RobustRetrieval GIR.Embedding

def constant (s : Mask) (d : Nat) (advice : Mask → Int) : Int :=
  signedFold s fun u => if weight u ≤ d then advice u else 0

def coefficient (s t : Mask) (d : Nat) : Int :=
  signedFold s fun u => if weight u ≤ d then 0 else
    if disjoint u t && decide (d < miss s t) then 1 else 0

theorem fold_mul (s : Mask) (f : Mask → Int) (z : Int) :
    signedFold s (fun u => f u*z) = signedFold s f*z := by
  induction s generalizing f with
  | nil => rfl
  | cons b s ih => cases b <;> simp only [signedFold,ih,Int.sub_mul]

theorem decode_linear (db : List Mask) (s : Mask) (d : Nat)
    (advice value : Mask → Int) :
    decode db s d (fun u _ => advice u) (fun t _ => value t) =
      constant s d advice + (db.map fun t => coefficient s t d * value t).sum := by
  unfold decode constant
  have hm : (db.map fun t => coefficient s t d * value t) =
      db.map (fun t => signedFold s (fun u =>
        (if weight u ≤ d then 0 else
          if disjoint u t && decide (d < miss s t) then (1 : Int) else 0)*value t)) := by
    apply List.map_congr_left
    intro t _
    exact (fold_mul s _ _).symm
  rw [hm, ← fold_sum, ← fold_add]
  apply fold_congr
  intro u _
  by_cases h : weight u ≤ d
  · simp [h]
    have hz (l : List Mask) : (l.map (fun _ => (0 : Int))).sum = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Int.zero_add]
    rw [hz db,Int.add_zero]
  · simp only [h, dite_false, ite_false, Int.zero_add,farHint]
    congr 1
    apply List.map_congr_left
    intro t _
    by_cases hd : disjoint u t = true <;> by_cases hm : d < miss s t <;> simp [hd,hm]

theorem coefficient_zero_near (s t : Mask) (d : Nat) (h : miss s t ≤ d) :
    coefficient s t d = 0 := by
  unfold coefficient
  have he : (fun u => if weight u ≤ d then (0 : Int) else
    if disjoint u t && decide (d < miss s t) then 1 else 0) = (fun _ => 0) := by
    funext u
    simp [show ¬ d < miss s t by omega]
  rw [he,fold_zero]

theorem recover_linear (db : List Mask) (s : Mask) (d : Nat) (value : Mask → Int)
    (hn : db.Nodup) (hs : s ∈ db)
    (hw : ∀ t ∈ db, s.length = t.length ∧ weight s = weight t) :
    constant s d (hintAt db value) + (db.map fun t => coefficient s t d * value t).sum =
      value s := by
  rw [← decode_linear]
  exact decode_correct db s d value hn hs hw _ _ (by intros; rfl) (by intros; rfl)

/-- Split a hint into two disjoint parts, including the case of equal labels. -/
theorem hint_split (db : List Mask) (value : Mask → Int) (u : Mask) (side : Mask → Bool) :
    hintAt db value u = hintAt db (fun t => if side t then value t else 0) u +
      hintAt db (fun t => if side t then 0 else value t) u := by
  induction db with
  | nil => rfl
  | cons a db ih =>
    simp only [hintAt,List.map_cons,List.sum_cons] at *
    by_cases h : disjoint u a = true <;> cases he : side a <;> simp [h] <;> omega

#print axioms decode_linear
#print axioms coefficient_zero_near
#print axioms recover_linear
#print axioms hint_split
end GIR.Linear
