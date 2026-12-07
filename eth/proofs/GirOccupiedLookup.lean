import Lean

/-! Lookup and finite sums on an occupied, uniquely keyed database.
    This module does not depend on a particular GIR address encoding. -/
namespace GIR.Occupied

/-- Read a slot by its public key; absent slots are zero-filled. -/
def read {α β : Type} [DecidableEq β] (key : α → β) (value : α → Int)
    (xs : List α) (q : β) : Int :=
  match xs.find? (fun s => decide (key s = q)) with
  | none => 0
  | some s => value s

theorem read_missing {α β : Type} [DecidableEq β] (key : α → β) (value : α → Int)
    (xs : List α) (q : β) (h : q ∉ xs.map key) : read key value xs q = 0 := by
  unfold read
  have hf : xs.find? (fun s => decide (key s = q)) = none := by
    apply List.find?_eq_none.mpr
    intro s hs he
    exact h (List.mem_map.mpr ⟨s,hs,of_decide_eq_true he⟩)
  rw [hf]

theorem read_present {α β : Type} [DecidableEq β] (key : α → β) (value : α → Int)
    (xs : List α) (s : α) (hn : (xs.map key).Nodup) (hs : s ∈ xs) :
    read key value xs (key s) = value s := by
  induction xs with
  | nil => simp at hs
  | cons a xs ih =>
    have hd := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hs with he | ht
    · subst a
      simp [read]
    · have hne : key a ≠ key s := fun h => hd.1 (List.mem_map.mpr ⟨s,ht,h.symm⟩)
      simpa [read,List.find?_cons,hne] using ih hd.2 ht

/-- Reindex any weighted slot sum by the unique public addresses. -/
theorem read_sum {α β : Type} [DecidableEq β] (key : α → β) (value : α → Int)
    (xs : List α) (f : β → Int) (hn : (xs.map key).Nodup) :
    ((xs.map key).map (fun q => f q * read key value xs q)).sum =
      (xs.map (fun s => f (key s) * value s)).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  simp [read_present key value xs s hn hs]

/-- A Boolean-filter cardinality is the corresponding sum of indicators. -/
theorem count_indicator {α : Type} (xs : List α) (p : α → Bool) :
    ((xs.filter p).length : Int) = (xs.map fun x => if p x then (1 : Int) else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,ih,Int.natCast_succ] <;> omega

/-- A filtered list of weighted terms omitting exactly the zero weights
    has the same sum. -/
theorem filterMap_zero_sum {α β : Type} (xs : List α) (c : α → Int)
    (term : α → β) (eval : β → Int) (h : ∀ x, c x = 0 → eval (term x) = 0) :
    ((xs.filterMap fun x => if c x = 0 then none else some (term x)).map eval).sum =
      (xs.map fun x => eval (term x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hz : c x = 0 <;> simp [hz,ih,h x]

#print axioms read_missing
#print axioms read_present
#print axioms read_sum
#print axioms count_indicator
#print axioms filterMap_zero_sum
end GIR.Occupied
