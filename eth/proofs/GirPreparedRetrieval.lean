import GirPreparedSupport
import GirContraction
import GirOccupiedLookup
import GirIndexedBlocks

/-! Candidate integration of the occupied-slot recovery theorem with the
actual prepared hint and linear term representations. Pending kernel replay. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def slotBit (x : Nat → Bool) (s : Slot) : Int := if x s.edge.2 then 1 else 0

def occupiedValue (b : List Slot) (x : Nat → Bool) : Mask → Int :=
  GIR.Occupied.read Slot.mask (slotBit x) b

theorem hintAt_occupied (b : List Slot) (x : Nat → Bool) (u : Mask)
    (hn : (b.map Slot.mask).Nodup) :
    hintAt (b.map Slot.mask) (occupiedValue b x) u =
      ((b.filter fun t => disjoint u t.mask && x t.edge.2).length : Int) := by
  rw [GIR.Occupied.count_indicator]
  unfold hintAt
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def,occupiedValue]
  rw [GIR.Occupied.read_present _ _ _ _ hn ht]
  cases hd : disjoint u t.mask <;> cases hx : x t.edge.2 <;> simp [hx,slotBit]

theorem hintVector_occupied (keys : List Mask) (b : List Slot) (x : Nat → Bool)
    (hn : (b.map Slot.mask).Nodup) :
    hintVector keys b x (fun _ => true) =
      keys.map (hintAt (b.map Slot.mask) (occupiedValue b x)) := by
  unfold hintVector
  apply List.map_congr_left
  intro u _
  simpa using (hintAt_occupied b x u hn).symm

/-- Exact recovery from occupied slots alone; missing slots need not be
    materialized. Reuses GirLinear.recover_linear unchanged. -/
theorem recover_occupied (b : List Slot) (s : Slot) (d : Nat) (x : Nat → Bool)
    (hn : (b.map Slot.mask).Nodup) (hs : s ∈ b)
    (hw : ∀ t ∈ b, s.mask.length = t.mask.length ∧ weight s.mask = weight t.mask) :
    GIR.Linear.constant s.mask d (hintAt (b.map Slot.mask) (occupiedValue b x)) +
      (b.map fun t => GIR.Linear.coefficient s.mask t.mask d * slotBit x t).sum =
        slotBit x s := by
  have hh := GIR.Linear.recover_linear (b.map Slot.mask) s.mask d (occupiedValue b x)
    hn (List.mem_map.mpr ⟨s,hs,rfl⟩) (by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact hw v hv)
  change GIR.Linear.constant s.mask d (hintAt (b.map Slot.mask) (occupiedValue b x)) +
    ((b.map Slot.mask).map fun t => GIR.Linear.coefficient s.mask t d *
      GIR.Occupied.read Slot.mask (slotBit x) b t).sum =
      GIR.Occupied.read Slot.mask (slotBit x) b s.mask at hh
  rw [GIR.Occupied.read_sum _ _ _ _ hn,GIR.Occupied.read_present _ _ _ _ hn hs] at hh
  exact hh

theorem occupied_advice_lookup (k d : Nat) (s : Slot) (b : List Slot)
    (x : Nat → Bool) (hn : (b.map Slot.mask).Nodup) (hs : s.mask.length = 2*k) :
    GIR.Linear.constant s.mask d
      (lookup (hintKeys (2*k) d) (hintVector (hintKeys (2*k) d) b x (fun _ => true))) =
    GIR.Linear.constant s.mask d (hintAt (b.map Slot.mask) (occupiedValue b x)) := by
  unfold GIR.Linear.constant
  apply fold_congr
  intro u hu
  by_cases h : weight u ≤ d
  · simp only [h,ite_true]
    rw [hintVector_occupied _ _ _ hn]
    apply lookup_mapped
    exact (mem_hintKeys _ _ _).mpr ⟨(subset_length u s.mask hu).trans hs,h⟩
  · simp [h]

private theorem fold_linear_atOne (ts : List LinearTerm) (axis : Nat)
    (remote : Bool) (x : Nat → Bool) (acc : Poly) :
    atOne (ts.foldl (fun a t =>
      if (t.degree[axis]! != 0) == remote && x t.varId then
        insertTerm t.degree t.coefficient a else a) acc) =
    atOne acc + (ts.map fun t =>
      if (t.degree[axis]! != 0) == remote && x t.varId then t.coefficient else 0).sum := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    split <;> simp_all [insert_atOne] <;> omega

theorem linearPart_atOne (p : Prepared) (eta : Hints) (axis : Nat) (remote : Bool)
    (i : Incidence) (x : Nat → Bool) :
    atOne (linearPart p eta axis remote i x) =
      (if remote then 0 else GIR.Linear.constant i.mask p.d
        (fun s => lookup p.keys eta[i.copy]! s)) +
      (i.terms.map fun t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then t.coefficient else 0).sum := by
  unfold linearPart
  rw [fold_linear_atOne,scalar_atOne]

private theorem split_linear_sum (ts : List LinearTerm) (axis : Nat) (x : Nat → Bool) :
    (ts.map (fun t => if (t.degree[axis]! != 0) == false && x t.varId then
      t.coefficient else 0)).sum +
      (ts.map (fun t => if (t.degree[axis]! != 0) == true && x t.varId then
        t.coefficient else 0)).sum =
      (ts.map (fun t => if x t.varId then t.coefficient else 0)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases hd : t.degree[axis]! = 0 <;> cases hx : x t.varId <;>
      simp [hd] at ih ⊢ <;> omega

theorem linearParts_atOne (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x : Nat → Bool) :
    atOne (linearPart p eta axis false i x) + atOne (linearPart p eta axis true i x) =
      GIR.Linear.constant i.mask p.d (fun s => lookup p.keys eta[i.copy]! s) +
        (i.terms.map fun t => if x t.varId then t.coefficient else 0).sum := by
  rw [linearPart_atOne,linearPart_atOne]
  simp only [Bool.false_eq_true,ite_false,ite_true,Int.zero_add]
  have h := split_linear_sum i.terms axis x
  omega

/-- This is the term list constructed by prepare, expressed without its
    enclosing flatMap. -/
def occupiedTerms (p : Placement) (d : Nat) (b : List Slot) (s : Slot) : List LinearTerm :=
  b.filterMap fun t =>
    let c := GIR.Linear.coefficient s.mask t.mask d
    if c == 0 then none else some
      ⟨t.edge.2,c,mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩

theorem occupiedTerms_sum (p : Placement) (d : Nat) (b : List Slot) (s : Slot) (x : Nat → Bool) :
    ((occupiedTerms p d b s).map fun t => if x t.varId then t.coefficient else 0).sum =
      (b.map fun t => GIR.Linear.coefficient s.mask t.mask d * slotBit x t).sum := by
  unfold occupiedTerms
  have hh := GIR.Occupied.filterMap_zero_sum b
    (fun t => GIR.Linear.coefficient s.mask t.mask d)
    (fun t => (⟨t.edge.2,GIR.Linear.coefficient s.mask t.mask d,
       mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩ : LinearTerm))
    (fun t => if x t.varId then t.coefficient else 0)
    (by intro t hz; simp [hz])
  simp only [beq_iff_eq] at *
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro t _
  cases hx : x t.edge.2 <;> simp [slotBit,hx]

/-- Actual prepared incidence recovery with its genuine advice entry.
    The next theorem should discharge these structural premises directly
    from prepare and the checked placement. -/
theorem prepared_incidence_recover (p : Prepared) (b : List Slot) (s : Slot)
    (i : Incidence) (eta : Hints) (axis : Nat) (x : Nat → Bool)
    (hk : p.keys = hintKeys (2*p.placement.k) p.d)
    (hn : (b.map Slot.mask).Nodup) (hs : s ∈ b)
    (hw : ∀ t ∈ b, s.mask.length = t.mask.length ∧ weight s.mask = weight t.mask)
    (hwidth : s.mask.length = 2*p.placement.k)
    (hm : i.mask = s.mask) (ht : i.terms = occupiedTerms p.placement p.d b s)
    (he : eta[i.copy]! = hintVector p.keys b x (fun _ => true)) :
    atOne (linearPart p eta axis false i x) + atOne (linearPart p eta axis true i x) =
      slotBit x s := by
  rw [linearParts_atOne,hm,ht,he,hk,occupiedTerms_sum,occupied_advice_lookup _ _ _ _ _ hn hwidth]
  exact recover_occupied b s p.d x hn hs hw

#print axioms hintAt_occupied
#print axioms recover_occupied
#print axioms occupied_advice_lookup
#print axioms linearParts_atOne
#print axioms occupiedTerms_sum
#print axioms prepared_incidence_recover

/-- The genuine advice vector in occupied-copy order. -/
def preparedAdvice (p : Prepared) (x : Nat → Bool) : Hints :=
  p.blocks.map fun b => hintVector p.keys b x (fun _ => true)

/-- Definitional view of the actual incidence constructor. -/
def preparedSlot (p : Placement) (d : Nat) (f : Formula)
    (j : Nat) (b : List Slot) (s : Slot) : Incidence :=
  ⟨s.edge,j,s.mask,((f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)).map Prod.snd |>.getD false,
    occupiedTerms p d b s⟩

/-- Discharge all incidence and advice correspondence hypotheses for every
    incidence emitted by the actual prepare and place implementations. -/
theorem prepare_recover (g k n d : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (axis : Nat) (x : Nat → Bool) :
    let p := place g k n (f.map (List.map Prod.fst))
    let prep := prepare p d f
    ∀ i ∈ prep.incidences,
      atOne (linearPart prep (preparedAdvice prep x) axis false i x) +
        atOne (linearPart prep (preparedAdvice prep x) axis true i x) =
      (if x i.edge.2 then 1 else 0) := by
  let rows := f.map (List.map Prod.fst)
  let p := place g k n rows
  let prep := prepare p d f
  change ∀ i ∈ prep.incidences,
    atOne (linearPart prep (preparedAdvice prep x) axis false i x) +
      atOne (linearPart prep (preparedAdvice prep x) axis true i x) =
      (if x i.edge.2 then 1 else 0)
  intro i hi
  have hi' : i ∈ (copies p).zipIdx.flatMap
      (fun z => z.1.map (preparedSlot p d f z.2 z.1)) := hi
  obtain ⟨b,hb,j,_hj,s,hs,he,had⟩ := GIR.IndexedBlocks.flatMap_origin (copies p)
    (preparedSlot p d f) (fun c => hintVector prep.keys c x (fun _ => true)) i hi'
  have hm (t : Slot) (ht : t ∈ b) : t.mask.length = 2*k ∧ weight t.mask = k := by
    have hc := hb
    unfold copies at hc
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hc
    exact (mem_addresses _ _).mp
      (place_mask_mem g k n rows t (List.mem_filter.mp ht).1)
  have hn := place_collision_free g k n rows hg hv b hb
  have hwidth := (hm s hs).1
  have hw : ∀ t ∈ b, s.mask.length = t.mask.length ∧ weight s.mask = weight t.mask := by
    intro t ht
    exact ⟨hwidth.trans (hm t ht).1.symm,(hm s hs).2.trans (hm t ht).2.symm⟩
  have hmask : i.mask = s.mask := by rw [he]; rfl
  have hterms : i.terms = occupiedTerms p d b s := by rw [he]; rfl
  have ha : (preparedAdvice prep x)[i.copy]! = hintVector prep.keys b x (fun _ => true) := by
    rw [he]
    exact had
  have hr := prepared_incidence_recover prep b s i (preparedAdvice prep x)
    axis x rfl hn hs hw hwidth hmask hterms ha
  have hedge : i.edge = s.edge := by rw [he]; rfl
  rw [hedge]
  exact hr

#print axioms prepare_recover
end GIR.Counting
