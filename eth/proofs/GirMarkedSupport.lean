import GirDegreeTruncation

/-! Axis-independent marked polynomial, exact support and owner partition.
    This is a mathematical specification; the runtime remains factored. -/
namespace GIR.Counting
open GIR.RobustRetrieval

def incidenceBudget (i : Incidence) : Nat :=
  (i.terms.map (fun t => t.degree.sum)).foldl max 0

private theorem max_fold_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max a x))

private theorem max_fold_mem (xs : List Nat) (a v : Nat) (hv : v ∈ xs) :
    v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with he | ht
    · subst x
      exact Nat.le_trans (Nat.le_max_right _ _) (max_fold_ge xs (max a v))
    · exact ih _ ht

theorem term_budget (i : Incidence) (t : LinearTerm) (ht : t ∈ i.terms) :
    t.degree.sum ≤ incidenceBudget i :=
  max_fold_mem _ _ _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

def markedLinear (p : Prepared) (eta : Hints) (i : Incidence) (x : Nat → Bool) : Poly :=
  i.terms.foldl (fun acc t =>
    if x t.varId then insertTerm t.degree t.coefficient acc else acc)
    (scalar (2*p.placement.k) (GIR.Linear.constant i.mask p.d
      (fun s => lookup p.keys eta[i.copy]! s)))

def markedLiteral (p : Prepared) (eta : Hints) (i : Incidence) (x : Nat → Bool) : Poly :=
  let l := markedLinear p eta i x
  if i.positive then add (scalar (2*p.placement.k) 1) (neg l) else l

def rowIncidences (p : Prepared) (row : Nat) : List Incidence :=
  p.incidences.filter (fun i => i.edge.1 == row)

def markedClause (p : Prepared) (eta : Hints) (row : Nat) (x : Nat → Bool) : Poly :=
  add (scalar (2*p.placement.k) 1)
    (neg (product (2*p.placement.k) ((rowIncidences p row).map
      (fun i => markedLiteral p eta i x))))

def markedFormula (p : Prepared) (eta : Hints) (x : Nat → Bool) : Poly :=
  product (2*p.placement.k) ((List.range p.placement.predicates.length).map
    (fun row => markedClause p eta row x))

private theorem upper_scalar (u b : Nat) (z : Int) : Supported (Upper u b) (scalar u z) :=
  supported_scalar _ _ _ ⟨by simp,by rw [GIR.IndexedBlocks.sum_replicate_zero]; omega⟩

theorem markedLinear_upper (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (eta : Hints) (i : Incidence) (hi : i ∈ p.incidences) (x : Nat → Bool) :
    Supported (Upper (2*p.placement.k) (incidenceBudget i)) (markedLinear p eta i x) := by
  let P := Upper (2*p.placement.k) (incidenceBudget i)
  have aux (ts : List LinearTerm) (acc : Poly) (ht : ∀ t ∈ ts, t ∈ i.terms)
      (hac : Supported P acc) :
      Supported P (ts.foldl (fun acc t =>
        if x t.varId then insertTerm t.degree t.coefficient acc else acc) acc) := by
    induction ts generalizing acc with
    | nil => exact hac
    | cons t ts ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun v hv => ht v (by simp [hv]))
      split
      · exact supported_insert _ _ _ _
          ⟨terms_width p cap hs i hi t (ht t (by simp)),term_budget i t (ht t (by simp))⟩ hac
      · exact hac
  unfold markedLinear
  exact aux _ _ (fun _ h => h) (upper_scalar _ _ _)

theorem markedLiteral_upper (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (eta : Hints) (i : Incidence) (hi : i ∈ p.incidences) (x : Nat → Bool) :
    Supported (Upper (2*p.placement.k) (incidenceBudget i)) (markedLiteral p eta i x) := by
  have h := markedLinear_upper p cap hs eta i hi x
  unfold markedLiteral
  dsimp only
  split
  · exact supported_add _ _ _ (upper_scalar _ _ _) (supported_neg _ _ h)
  · exact h

def rowBudget (p : Prepared) (row : Nat) : Nat :=
  ((rowIncidences p row).map incidenceBudget).sum

theorem markedClause_upper (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (eta : Hints) (row : Nat) (x : Nat → Bool) :
    Supported (Upper (2*p.placement.k) (rowBudget p row)) (markedClause p eta row x) := by
  unfold markedClause
  apply supported_add
  · exact upper_scalar _ _ _
  · apply supported_neg
    exact upper_product _ _ _ incidenceBudget (fun i hi =>
      markedLiteral_upper p cap hs eta i (List.mem_filter.mp hi).1 x)

private theorem nat_sum_add (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x+g x).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem nat_sum_zero (xs : List α) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem nat_sum_single (keys : List Nat) (a v : Nat)
    (hn : keys.Nodup) (hm : a ∈ keys) :
    (keys.map fun k => if a = k then v else 0).sum = v := by
  induction keys with
  | nil => simp at hm
  | cons k ks ih =>
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he | ht
    · subst k
      have hz : (ks.map fun k => if a = k then v else 0) =
          ks.map (fun _ => (0 : Nat)) := by
        apply List.map_congr_left
        intro k hk
        have hne : a ≠ k := fun he => hh.1 (he ▸ hk)
        simp [hne]
      simp [hz,nat_sum_zero]
    · have hne : a ≠ k := fun he => hh.1 (he ▸ ht)
      simp [hne,ih hh.2 ht]

/-- Exact weighted grouping, allowing unequal weights for the same key. -/
theorem grouped_budget (xs : List α) (keys : List Nat) (key w : α → Nat)
    (hn : keys.Nodup) (hc : ∀ x ∈ xs, key x ∈ keys) :
    (keys.map fun k => ((xs.filter fun x => key x == k).map w).sum).sum =
      (xs.map w).sum := by
  induction xs with
  | nil => simp [nat_sum_zero]
  | cons x xs ih =>
    have he : (keys.map fun k => (((x::xs).filter fun y => key y == k).map w).sum) =
        keys.map (fun k => (if key x == k then w x else 0) +
          ((xs.filter fun y => key y == k).map w).sum) := by
      apply List.map_congr_left
      intro k _
      by_cases h : key x = k <;> simp [h]
    rw [he,nat_sum_add,show (keys.map fun k => if key x == k then w x else 0).sum = w x from by
        simpa only [beq_iff_eq] using nat_sum_single keys (key x) (w x) hn (hc x (by simp)),
      ih (fun y hy => hc y (by simp [hy]))]
    rfl

theorem rowBudget_sum (p : Prepared) (n m : Nat) (h : FiniteLocality p n m) :
    ((List.range p.placement.predicates.length).map (rowBudget p)).sum =
      (p.incidences.map incidenceBudget).sum := by
  unfold rowBudget rowIncidences
  apply grouped_budget _ _ (fun i : Incidence => i.edge.1) incidenceBudget List.nodup_range
  intro i hi
  apply List.mem_range.mpr
  rw [h.lengths.2]
  exact (h.endpoints i hi).1

/-- The actual support gate supplies the total-degree cap of the full
    axis-independent marked formula, not merely individual retrieval terms. -/
theorem markedFormula_upper (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true)
    (eta : Hints) (x : Nat → Bool) :
    Supported (Upper (2*p.placement.k) ((2*p.placement.k)*cap))
      (markedFormula p eta x) := by
  unfold markedFormula
  have hh := upper_product (2*p.placement.k) (List.range p.placement.predicates.length)
    (fun row => markedClause p eta row x) (rowBudget p)
    (fun row _ => markedClause_upper p cap hs eta row x)
  rw [rowBudget_sum p n m h] at hh
  have hb : (p.incidences.map incidenceBudget).sum ≤ (2*p.placement.k)*cap :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2
  exact supported_mono hh (fun e he => ⟨he.1,Nat.le_trans he.2 hb⟩)

private theorem owner_weight_sum (u cap : Nat) (e : Exponent)
    (he : Upper u (u*cap) e) (hu : 0 < u) :
    ((List.range u).map fun a => if owner cap e == some a then (1 : Int) else 0).sum = 1 := by
  obtain ⟨a,ha⟩ := owner_exists cap e (by rw [he.1]; exact hu)
    (by rw [he.1]; exact he.2)
  have hidx := (owner_some_spec cap e a ha).1
  have hm : a ∈ List.range u := List.mem_range.mpr (by rw [← he.1]; exact hidx)
  have h : ((List.range u).map fun b => if owner cap e == some b then (1 : Int) else 0) =
      (List.range u).map (fun b => if b = a then (1 : Int) else 0) := by
    apply List.map_congr_left
    intro b _
    rw [ha]
    by_cases hb : b = a <;> simp [hb,Ne.symm]
  rw [h]
  exact int_sum_single _ _ _ List.nodup_range hm

private theorem sum_int_scale (xs : List α) (f : α → Int) (c : Int) :
    (xs.map fun x => c*f x).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

/-- Every stored signed term contributes to exactly one geographic owner.
    Cancellation and repeated keys are allowed. -/
theorem ownership_partition (u cap : Nat) (q : Poly)
    (hu : 0 < u) (hq : Supported (Upper u (u*cap)) q) :
    ((List.range u).map fun a => ownedSum cap a q).sum = atOne q := by
  have he : ((List.range u).map fun a => ownedSum cap a q) =
      (List.range u).map (fun a => (q.map fun t =>
        t.2*(if owner cap t.1 == some a then 1 else 0)).sum) := by
    apply List.map_congr_left
    intro a _
    rw [ownedSum_observe]
    rfl
  rw [he,int_sum_swap]
  unfold atOne
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [sum_int_scale,owner_weight_sum u cap t.1 (hq t ht) hu,Int.mul_one]

theorem markedFormula_ownership (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true) (hk : 0 < p.placement.k)
    (eta : Hints) (x : Nat → Bool) :
    ((List.range (2*p.placement.k)).map fun a => ownedSum cap a (markedFormula p eta x)).sum =
      atOne (markedFormula p eta x) :=
  ownership_partition _ _ _ (by omega) (markedFormula_upper p n m cap h hs eta x)

#print axioms term_budget
#print axioms markedLinear_upper
#print axioms markedClause_upper
#print axioms grouped_budget
#print axioms rowBudget_sum
#print axioms markedFormula_upper
#print axioms ownership_partition
#print axioms markedFormula_ownership

end GIR.Counting
