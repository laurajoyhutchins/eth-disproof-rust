import Lean

/-! Exact index correspondence for occupied block enumeration. -/
namespace GIR.IndexedBlocks

theorem map_get_of_mem_zipIdx {α β : Type} [Inhabited β] (xs : List α)
    (f : α → β) (z : α × Nat) (hz : z ∈ xs.zipIdx) :
    z.1 ∈ xs ∧ z.2 < xs.length ∧ (xs.map f)[z.2]! = f z.1 := by
  rcases z with ⟨x,i⟩
  have h := List.mem_zipIdx hz
  simp only [Nat.zero_add,Nat.sub_zero] at h
  have hi : i < xs.length := h.2.1
  refine ⟨?_,hi,?_⟩
  · rw [h.2.2]
    exact List.getElem_mem hi
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [h.2.2]

/-- Every prepared item produced by a nested block/slot map retains a
    genuine block index, and mapped block advice is found at that index. -/
theorem flatMap_origin {α β γ : Type} [Inhabited γ] (bs : List (List α))
    (build : Nat → List α → α → β) (advice : List α → γ)
    (i : β) (hi : i ∈ bs.zipIdx.flatMap (fun z => z.1.map (build z.2 z.1))) :
    ∃ b ∈ bs, ∃ j < bs.length, ∃ s ∈ b,
      i = build j b s ∧ (bs.map advice)[j]! = advice b := by
  obtain ⟨z,hz,he⟩ := List.mem_flatMap.mp hi
  obtain ⟨s,hs,h⟩ := List.mem_map.mp he
  have hidx := map_get_of_mem_zipIdx bs advice z hz
  exact ⟨z.1,hidx.1,z.2,hidx.2.1,s,hs,h.symm,hidx.2.2⟩

/-- An all-zero list is preserved by the maximum and sum reductions used
    by the actual marker-degree admission checker. -/
theorem sum_zero_of_all (xs : List Nat) (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [hx,ht]

theorem max_zero_of_all (xs : List Nat) (h : ∀ x ∈ xs, x = 0) : xs.foldl max 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa [hx] using ht

theorem get_replicate {α : Type} [Inhabited α] (n i : Nat) (a : α) (hi : i < n) :
    (List.replicate n a)[i]! = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [List.replicate_succ]
    | succ i =>
      have h := ih i (by omega)
      rw [List.getElem!_eq_getElem?_getD] at h
      simpa [List.replicate_succ] using h

theorem sum_replicate_zero (n : Nat) : (List.replicate n (0 : Nat)).sum = 0 :=
  sum_zero_of_all _ (fun _ hx => (List.mem_replicate.mp hx).2)

#print axioms map_get_of_mem_zipIdx
#print axioms flatMap_origin
#print axioms sum_zero_of_all
#print axioms max_zero_of_all
#print axioms get_replicate
#print axioms sum_replicate_zero
end GIR.IndexedBlocks
