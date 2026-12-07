import GirLocalAssignments

/-! Concrete coordinate and finite-index receipts for the scheduled scheme. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

theorem mismatches_coordinate (x y : Address) (axis : Nat)
    (hx : axis < x.length) (hy : axis < y.length) :
    (mismatches x y)[axis]! = (if x[axis]! == y[axis]! then 0 else 1) := by
  induction x generalizing y axis with
  | nil => simp at hx
  | cons a x ih =>
    cases y with
    | nil => simp at hy
    | cons b y =>
      cases axis with
      | zero => rfl
      | succ axis =>
        have h := ih y axis (by simpa using hx) (by simpa using hy)
        simpa only [mismatches,List.zipWith_cons_cons,List.getElem!_cons_succ] using h

structure FiniteLocality (p : Prepared) (n m : Nat) : Prop where
  lengths : p.placement.variables.length = n ∧ p.placement.predicates.length = m
  addresses : ∀ v ∈ p.placement.variables ++ p.placement.predicates,
    v.length = 2*p.placement.k ∧ ∀ c ∈ v, c < p.placement.g
  endpoints : ∀ i ∈ p.incidences, i.edge.1 < m ∧ i.edge.2 < n
  terms : ∀ i ∈ p.incidences, ∀ t ∈ i.terms, t.varId < n
  markers : ∀ i ∈ p.incidences, ∀ t ∈ i.terms, ∀ axis < 2*p.placement.k,
    t.degree[axis]! = (if p.placement.predicates[i.edge.1]![axis]! ==
      p.placement.variables[t.varId]![axis]! then 0 else 1)

theorem place_finite_locality (g k n d : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    FiniteLocality (prepare (place g k n (f.map (List.map Prod.fst))) d f) n f.length := by
  let rows := f.map (List.map Prod.fst)
  let q := place g k n rows
  let p := prepare q d f
  have he (i : Incidence) (hi : i ∈ p.incidences) : i.edge ∈ edges rows := by
    rw [← place_edges g k n rows]
    exact (prepared_edge_coverage q d f i.edge).mpr ⟨i,hi,rfl⟩
  have hs (s : Slot) (h : s ∈ q.slots) : s.edge ∈ edges rows := by
    rw [← place_edges g k n rows]
    exact List.mem_map.mpr ⟨s,h,rfl⟩
  change FiniteLocality p n f.length
  constructor
  · change ((List.range n).map (vertexColor g (2*k))).length = n ∧
      (predColors g (2*k) rows).length = f.length
    simp [predColors,rows]
  · exact colors_valid g (2*k) n rows hg
  · intro i hi
    have h := edge_indices n rows hv i.edge (he i hi)
    simpa [rows] using h
  · intro i hi t ht
    obtain ⟨c,hc,s,hsc,v,hvc,_,_,hvar,_,_,_⟩ := prepared_term_origin q d f i hi t ht
    have hslot := (copies_cover_slot q v).mpr ⟨c,hc,hvc⟩
    rw [hvar]
    exact (edge_indices n rows hv v.edge (hs v hslot)).2
  · intro i hi t ht axis ha
    obtain ⟨c,hc,s,hsc,v,hvc,hedge,_,hvar,_,_,hm⟩ :=
      prepared_term_origin q d f i hi t ht
    have hslot := (copies_cover_slot q v).mpr ⟨c,hc,hvc⟩
    have hslot' := (copies_cover_slot q s).mpr ⟨c,hc,hsc⟩
    have hv' := pair_valid g (2*k) n rows hg hv v.edge (hs v hslot)
    have hs' := pair_valid g (2*k) n rows hg hv s.edge (hs s hslot')
    change axis < 2*k at ha
    change t.degree[axis]! = (if q.predicates[i.edge.1]![axis]! ==
      q.variables[t.varId]![axis]! then 0 else 1)
    rw [hm,hedge,hvar]
    apply mismatches_coordinate
    · change axis < (pairOf q.variables q.predicates s.edge).2.length
      have hw : (pairOf q.variables q.predicates s.edge).2.length = 2*k := hs'.2.1
      rw [hw]
      exact ha
    · change axis < (pairOf q.variables q.predicates v.edge).1.length
      have hw : (pairOf q.variables q.predicates v.edge).1.length = 2*k := hv'.1.1
      rw [hw]
      exact ha

theorem direct_finite_locality (g k n : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    FiniteLocality (directPrepared g k n f) n f.length := by
  let p := directPrepared g k n f
  have he (i : Incidence) (hi : i ∈ p.incidences) : i.edge.1 < f.length ∧ i.edge.2 < n := by
    have hm : i.edge ∈ edges (f.map (List.map Prod.fst)) := by
      rw [← direct_edges g k n f]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    simpa using edge_indices n (f.map (List.map Prod.fst)) hv i.edge hm
  change FiniteLocality p n f.length
  constructor
  · simp [p,directPrepared]
  · intro v hm
    change v ∈ List.replicate n (List.replicate (2*k) (0 : Nat)) ++
      List.replicate f.length (List.replicate (2*k) (0 : Nat)) at hm
    have h : v = List.replicate (2*k) 0 := by
      rcases List.mem_append.mp hm with h | h
      · exact (List.mem_replicate.mp h).2
      · exact (List.mem_replicate.mp h).2
    subst v
    change (List.replicate (2*k) (0 : Nat)).length = 2*k ∧
      ∀ c ∈ List.replicate (2*k) (0 : Nat), c < g
    refine ⟨by simp,?_⟩
    intro c hc
    rw [(List.mem_replicate.mp hc).2]
    exact hg
  · exact he
  · intro i hi t ht
    have hj := (he i hi).2
    obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
    have ht' : t = ⟨j,1,List.replicate (2*k) 0⟩ := by simpa using ht
    subst t
    exact hj
  · intro i hi t ht axis ha
    have hj := he i hi
    obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
    have ht' : t = ⟨j,1,List.replicate (2*k) 0⟩ := by simpa using ht
    subst t
    change axis < 2*k at ha
    change (List.replicate (2*k) (0 : Nat))[axis]! =
      (if ((List.replicate f.length (List.replicate (2*k) (0 : Nat)))[row]!)[axis]! ==
        ((List.replicate n (List.replicate (2*k) (0 : Nat)))[j]!)[axis]! then 0 else 1)
    rw [GIR.IndexedBlocks.get_replicate _ _ _ hj.1,
      GIR.IndexedBlocks.get_replicate _ _ _ hj.2,
      GIR.IndexedBlocks.get_replicate _ _ _ ha]
    rfl

theorem scheduled_finite_locality (a b g n : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    FiniteLocality (scheduledPrepared a b g n f) n f.length := by
  unfold scheduledPrepared
  dsimp only
  split
  · exact direct_finite_locality _ _ _ _ hg hv
  · exact place_finite_locality _ _ _ _ _ hg hv

def FiniteAgree (p : Prepared) (axis color : Nat) (x y : Nat → Bool) : Prop :=
  ∀ j < p.placement.variables.length, p.placement.variables[j]![axis]! = color → x j = y j

theorem finite_color_bound (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (j axis : Nat) (hj : j < p.placement.variables.length) (ha : axis < 2*p.placement.k) :
    p.placement.variables[j]![axis]! < p.placement.g := by
  have hmem : p.placement.variables[j]! ∈ p.placement.variables := by
    rw [getElem!_pos p.placement.variables j hj]
    exact List.getElem_mem hj
  have hv := h.addresses _ (List.mem_append_left _ hmem)
  have hi : axis < (p.placement.variables[j]!).length := by omega
  rw [getElem!_pos (p.placement.variables[j]!) axis hi]
  exact hv.2 _ (List.getElem_mem hi)

theorem finite_local_linear (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (eta : Hints) (axis : Nat) (ha : axis < 2*p.placement.k) (i : Incidence)
    (hi : i ∈ p.incidences) (x y : Nat → Bool)
    (hx : FiniteAgree p axis p.placement.predicates[i.edge.1]![axis]! x y) :
    linearPart p eta axis false i x = linearPart p eta axis false i y := by
  apply linearPart_congr
  intro t ht hr
  have hz : t.degree[axis]! = 0 := by simpa using hr
  have hm := h.markers i hi t ht axis ha
  rw [hz] at hm
  have he : (p.placement.predicates[i.edge.1]![axis]! ==
      p.placement.variables[t.varId]![axis]!) = true := by
    split at hm
    · assumption
    · omega
  exact hx t.varId (by rw [h.lengths.1]; exact h.terms i hi t ht) (beq_iff_eq.mp he).symm

theorem finite_remote_linear (p : Prepared) (n m cap : Nat) (h : FiniteLocality p n m)
    (hs : supportOK p cap = true) (eta : Hints) (axis : Nat)
    (ha : axis < 2*p.placement.k) (i : Incidence) (hi : i ∈ p.incidences)
    (x y : Nat → Bool)
    (hx : FiniteAgree p axis p.placement.variables[i.edge.2]![axis]! x y) :
    linearPart p eta axis true i x = linearPart p eta axis true i y := by
  apply linearPart_congr
  intro t ht hr
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).1 i hi
  have hc' := List.all_eq_true.mp hc t ht
  have hc'' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc').2 axis
    (List.mem_range.mpr ha)
  apply hx t.varId (by rw [h.lengths.1]; exact h.terms i hi t ht)
  rcases Bool.or_eq_true_iff.mp hc'' with hl | hr'
  · have hm := h.markers i hi t ht axis ha
    have he := (beq_iff_eq.mp hl).symm
    rw [he] at hm
    simp only [BEq.rfl,ite_true] at hm
    rw [hm] at hr
    contradiction
  · exact beq_iff_eq.mp hr'

theorem finite_clause_local (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (eta : Hints) (axis row : Nat) (ha : axis < 2*p.placement.k)
    (selected : List (Incidence × Bool))
    (hs : ∀ z ∈ selected, z.1 ∈ p.incidences) (x y : Nat → Bool)
    (hx : FiniteAgree p axis p.placement.predicates[row]![axis]! x y) :
    clausePart p eta axis row selected x = clausePart p eta axis row selected y := by
  apply clausePart_congr
  intro z hz he
  apply finite_local_linear p n m h eta axis ha z.1 (hs z hz) x y
  rw [he]
  exact hx

/-- The joined global assignment agrees with the actual local lookup. -/
theorem join_agrees (p : Prepared) (axis color : Nat) (bs : Nat → Mask) :
    FiniteAgree p axis color (joinAssignment p axis bs)
      (readBits (clusterVars p axis color) (bs color)) := by
  intro j _ hc
  unfold joinAssignment
  dsimp only
  rw [hc]

#print axioms mismatches_coordinate
#print axioms place_finite_locality
#print axioms direct_finite_locality
#print axioms scheduled_finite_locality
#print axioms finite_color_bound
#print axioms finite_local_linear
#print axioms finite_remote_linear
#print axioms finite_clause_local
#print axioms join_agrees

end GIR.Counting
