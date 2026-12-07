import GirUnifiedScheme

/-! Input correspondence and run selection for the verified functional scheme. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

private theorem zipIdx_contains (xs : List α) (x : α) (hx : x ∈ xs) (start : Nat) :
    ∃ j, (x,j) ∈ xs.zipIdx start := by
  induction xs generalizing start with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      exact ⟨start,by simp [List.zipIdx_cons]⟩
    · obtain ⟨j,hj⟩ := ih ht (start+1)
      exact ⟨j,by simp [List.zipIdx_cons,hj]⟩

/-- The occupied copy partition contains precisely the original slots. -/
theorem copies_cover_slot (p : Placement) (s : Slot) :
    s ∈ p.slots ↔ ∃ c ∈ copies p, s ∈ c := by
  constructor
  · intro hs
    refine ⟨p.slots.filter (fun t => copyKey t == copyKey s),?_,?_⟩
    · unfold copies
      apply List.mem_map.mpr
      exact ⟨copyKey s,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩),rfl⟩
    · exact List.mem_filter.mpr ⟨hs,by simp⟩
  · rintro ⟨c,hc,hs⟩
    unfold copies at hc
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hc
    exact (List.mem_filter.mp hs).1

theorem prepared_edge_coverage (p : Placement) (d : Nat) (f : Formula) (e : Edge) :
    e ∈ p.slots.map Slot.edge ↔ ∃ i ∈ (prepare p d f).incidences, i.edge = e := by
  constructor
  · intro he
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
    obtain ⟨c,hc,hsc⟩ := (copies_cover_slot p s).mp hs
    obtain ⟨j,hj⟩ := zipIdx_contains (copies p) c hc 0
    refine ⟨preparedSlot p d f j c s,?_,rfl⟩
    change preparedSlot p d f j c s ∈ (copies p).zipIdx.flatMap
      (fun z => z.1.map (preparedSlot p d f z.2 z.1))
    exact List.mem_flatMap.mpr ⟨(c,j),hj,List.mem_map.mpr ⟨s,hsc,rfl⟩⟩
  · rintro ⟨i,hi,he⟩
    change i ∈ (copies p).zipIdx.flatMap
      (fun z => z.1.map (preparedSlot p d f z.2 z.1)) at hi
    obtain ⟨c,hc,j,_,s,hs,rfl,_⟩ := GIR.IndexedBlocks.flatMap_origin (copies p)
      (preparedSlot p d f) (fun _ => (0 : Nat)) i hi
    exact List.mem_map.mpr ⟨s,(copies_cover_slot p s).mpr ⟨c,hc,hs⟩,he⟩

private def directInc (k row : Nat) (l : Literal) : Incidence :=
  ⟨(row,l.1),0,[],l.2,[⟨l.1,1,List.replicate (2*k) 0⟩]⟩

private theorem direct_edges_aux (k : Nat) (f : Formula) (start : Nat) :
    ((f.zipIdx start).flatMap (fun z => z.1.map (directInc k z.2))).map Incidence.edge =
      ((f.map (List.map Prod.fst)).zipIdx start).flatMap
        (fun z => z.1.map (fun j => (z.2,j))) := by
  induction f generalizing start with
  | nil => rfl
  | cons row f ih =>
    simp only [List.zipIdx_cons,List.flatMap_cons,List.map_append,List.map_cons,
      List.map_map,ih]
    rfl

theorem direct_edges (g k n : Nat) (f : Formula) :
    (directPrepared g k n f).incidences.map Incidence.edge =
      edges (f.map (List.map Prod.fst)) := direct_edges_aux k f 0

/-- All graph incidences are represented; the prepared list also has the
    exact original incidence cardinality, even after reordering by block. -/
theorem scheduled_edge_coverage (a b g n : Nat) (f : Formula) :
    let p := scheduledPrepared a b g n f
    let es := edges (f.map (List.map Prod.fst))
    p.incidences.length = es.length ∧
      ∀ e, e ∈ es ↔ ∃ i ∈ p.incidences, i.edge = e := by
  let k := universalK (4*b)
  let rows := f.map (List.map Prod.fst)
  change (scheduledPrepared a b g n f).incidences.length = (edges rows).length ∧
    ∀ e, e ∈ edges rows ↔ ∃ i ∈ (scheduledPrepared a b g n f).incidences, i.edge = e
  by_cases h : n < paddingThreshold g k
  · have hp : scheduledPrepared a b g n f = directPrepared g k n f := by
      simp [scheduledPrepared,k,h]
    rw [hp]
    have he := direct_edges g k n f
    refine ⟨by simpa using congrArg List.length he,?_⟩
    intro e
    rw [← he]
    exact List.mem_map
  · let p := place g k n rows
    let d := universalD a (4*b)
    have hp : scheduledPrepared a b g n f = prepare p d f := by
      simp [scheduledPrepared,k,p,d,rows,h]
    rw [hp]
    have he := place_edges g k n rows
    refine ⟨?_,?_⟩
    · rw [prepared_length]
      simpa using congrArg List.length he
    · intro e
      rw [← he]
      exact prepared_edge_coverage p d f e

theorem prepared_marker_distance (p : Placement) (d : Nat) (f : Formula)
    (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (t : LinearTerm) (ht : t ∈ i.terms) :
    t.degree.sum = distance p.predicates[i.edge.1]! p.variables[t.varId]! := by
  obtain ⟨c,_,s,_,v,_,he,_,hv,_,_,hm⟩ := prepared_term_origin p d f i hi t ht
  rw [hm,mismatches_sum,he,hv]

private theorem distance_self (x : Address) : distance x x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [distance,ih]

theorem direct_marker_distance (g k n : Nat) (f : Formula)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (i : Incidence) (hi : i ∈ (directPrepared g k n f).incidences)
    (t : LinearTerm) (ht : t ∈ i.terms) :
    t.degree.sum = distance (directPrepared g k n f).placement.predicates[i.edge.1]!
      (directPrepared g k n f).placement.variables[t.varId]! := by
  have he : i.edge ∈ edges (f.map (List.map Prod.fst)) := by
    rw [← direct_edges g k n f]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  have hj := edge_indices n (f.map (List.map Prod.fst)) hv i.edge he
  obtain ⟨row,j,v,rfl⟩ := direct_incidence_origin g k n f i hi
  have ht' : t = ⟨j,1,List.replicate (2*k) 0⟩ := by simpa using ht
  subst t
  have hr : row < f.length := by simpa using hj.1
  have hvar : j < n := hj.2
  change (List.replicate (2*k) (0 : Nat)).sum =
    distance (List.replicate f.length (List.replicate (2*k) (0 : Nat)))[row]!
      (List.replicate n (List.replicate (2*k) (0 : Nat)))[j]!
  rw [GIR.IndexedBlocks.get_replicate _ _ _ hr,GIR.IndexedBlocks.get_replicate _ _ _ hvar,
    distance_self,GIR.IndexedBlocks.sum_replicate_zero]

theorem scheduled_geographic_distance (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let p := scheduledPrepared a b g n f
    ∀ i ∈ p.incidences, ∀ t ∈ i.terms,
      b*distance p.placement.predicates[i.edge.1]! p.placement.variables[t.varId]! ≤
        a*(2*universalK (4*b)) := by
  let p := scheduledPrepared a b g n f
  change ∀ i ∈ p.incidences, ∀ t ∈ i.terms,
    b*distance p.placement.predicates[i.edge.1]! p.placement.variables[t.varId]! ≤
      a*(2*universalK (4*b))
  intro i hi t ht
  have h := (scheduled_scheme a b g n f ha hab hg hv).geographic i hi t ht
  have hm : t.degree.sum =
      distance p.placement.predicates[i.edge.1]! p.placement.variables[t.varId]! := by
    by_cases hs : n < paddingThreshold g (universalK (4*b))
    · simpa [p,scheduledPrepared,hs] using
        direct_marker_distance g (universalK (4*b)) n f hv i
          (by simpa [p,scheduledPrepared,hs] using hi) t ht
    · let q := place g (universalK (4*b)) n (f.map (List.map Prod.fst))
      let d := universalD a (4*b)
      have hp : p = prepare q d f := by simp [p,scheduledPrepared,hs,q,d]
      rw [hp] at hi ⊢
      exact prepared_marker_distance q d f i hi t ht
  rw [← hm]
  exact h

/-- Successful structural admission selects exactly this prepared object
    and cap. The sign of the result still depends on counting correctness. -/
theorem scheduled_run_eq (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    scheduledRun a b g n f =
      let z := countPrepared (scheduledPrepared a b g n f) (scheduledCap a b g n)
      if z < 0 then none else some z.toNat := by
  have hk := scheduled_k_pos b (by omega)
  by_cases h : n < paddingThreshold g (universalK (4*b))
  · simp [scheduledRun,scheduledPrepared,scheduledCap,directRun,ha,hab,hg,hk,hv,h,
      direct_support]
  · have had := universal_prepared_admission a b g n f ha hab hg hv (Nat.le_of_not_gt h)
    dsimp only at had
    simp [scheduledRun,scheduledPrepared,scheduledCap,admittedRun,ha,hab,hg,hv,h,
      had.1,had.2.1,had.2.2.1,had.2.2.2]

#print axioms copies_cover_slot
#print axioms prepared_edge_coverage
#print axioms direct_edges
#print axioms scheduled_edge_coverage
#print axioms prepared_marker_distance
#print axioms direct_marker_distance
#print axioms scheduled_geographic_distance
#print axioms scheduled_run_eq

end GIR.Counting
