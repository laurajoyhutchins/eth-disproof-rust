import GirClusterExpansion

/-! Local assignment coordinates and locality of the actual factors. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

/-- Exactly the assignment lookup used in clusterSum. -/
def readBits (js : List Nat) (bits : Mask) (j : Nat) : Bool :=
  (js.zip bits).any (fun (v,b) => v == j && b)

private theorem readBits_cons (i j : Nat) (js : List Nat) (b : Bool) (bits : Mask) :
    readBits (i::js) (b::bits) j = ((i == j && b) || readBits js bits j) := rfl

private theorem readBits_cons_ne (i j : Nat) (js : List Nat) (b : Bool) (bits : Mask)
    (h : i ≠ j) :
    readBits (i::js) (b::bits) j = readBits js bits j := by
  rw [readBits_cons]
  have hb : (i == j) = false := by simp [h]
  rw [hb]
  rfl

theorem readBits_missing (js : List Nat) (bits : Mask) (j : Nat) (h : j ∉ js) :
    readBits js bits j = false := by
  induction js generalizing bits with
  | nil => rfl
  | cons i js ih =>
    cases bits with
    | nil => rfl
    | cons b bits =>
      have hn : i ≠ j := fun he => h (by simp [he])
      rw [readBits_cons_ne _ _ _ _ _ hn]
      exact ih bits (fun hm => h (by simp [hm]))

theorem readBits_map (js : List Nat) (x : Nat → Bool) (j : Nat) (hj : j ∈ js) :
    readBits js (js.map x) j = x j := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    simp only [List.map_cons]
    by_cases he : i = j
    · subst i
      rw [readBits_cons]
      by_cases hm : j ∈ js
      · rw [ih hm]
        cases x j <;> simp
      · rw [readBits_missing js (js.map x) j hm]
        simp
    · have hm : j ∈ js := by simpa [Ne.symm he] using hj
      rw [readBits_cons_ne _ _ _ _ _ he]
      exact ih hm

/-- Reading and re-encoding the actual local bit vector is lossless. -/
theorem readBits_roundtrip (js : List Nat) (bits : Mask)
    (hn : js.Nodup) (hl : bits.length = js.length) :
    js.map (readBits js bits) = bits := by
  induction js generalizing bits with
  | nil => cases bits <;> simp_all
  | cons j js ih =>
    cases bits with
    | nil => simp at hl
    | cons b bits =>
      have hn' := List.nodup_cons.mp hn
      have hlen : bits.length = js.length := by simpa using hl
      have he : (js.map (readBits (j::js) (b::bits))) =
          js.map (readBits js bits) := by
        apply List.map_congr_left
        intro i hi
        exact readBits_cons_ne j i js b bits (fun h => hn'.1 (h ▸ hi))
      have hhead : readBits (j::js) (b::bits) j = b := by
        rw [readBits_cons,readBits_missing js bits j hn'.1]
        simp
      rw [List.map_cons,hhead,he,ih bits hn'.2 hlen]

def clusterVars (p : Prepared) (axis color : Nat) : List Nat :=
  (List.range p.placement.variables.length).filter fun j =>
    p.placement.variables[j]![axis]! == color

theorem clusterVars_mem (p : Prepared) (axis color j : Nat) :
    j ∈ clusterVars p axis color ↔
      j < p.placement.variables.length ∧ p.placement.variables[j]![axis]! = color := by
  simp [clusterVars]

theorem clusterVars_nodup (p : Prepared) (axis color : Nat) :
    (clusterVars p axis color).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

def splitAssignment (p : Prepared) (axis : Nat) (x : Nat → Bool) (color : Nat) : Mask :=
  (clusterVars p axis color).map x

def joinAssignment (p : Prepared) (axis : Nat) (bs : Nat → Mask) (j : Nat) : Bool :=
  let c := p.placement.variables[j]![axis]!
  readBits (clusterVars p axis c) (bs c) j

theorem splitAssignment_mem (p : Prepared) (axis color : Nat) (x : Nat → Bool) :
    splitAssignment p axis x color ∈ words (clusterVars p axis color).length := by
  rw [mem_words]
  simp [splitAssignment]

theorem join_split (p : Prepared) (axis j : Nat) (x : Nat → Bool)
    (hj : j < p.placement.variables.length) :
    joinAssignment p axis (splitAssignment p axis x) j = x j := by
  unfold joinAssignment splitAssignment
  apply readBits_map
  exact (clusterVars_mem _ _ _ _).mpr ⟨hj,rfl⟩

theorem split_join (p : Prepared) (axis color : Nat) (bs : Nat → Mask)
    (hb : bs color ∈ words (clusterVars p axis color).length) :
    splitAssignment p axis (joinAssignment p axis bs) color = bs color := by
  unfold splitAssignment
  have he : (clusterVars p axis color).map (joinAssignment p axis bs) =
      (clusterVars p axis color).map (readBits (clusterVars p axis color) (bs color)) := by
    apply List.map_congr_left
    intro j hj
    have hc := (clusterVars_mem _ _ _ _).mp hj
    unfold joinAssignment
    dsimp only
    rw [hc.2]
  rw [he]
  exact readBits_roundtrip _ _ (clusterVars_nodup _ _ _) ((mem_words _ _).mp hb)

/-- Agreement is required only on the designated cluster. -/
def AgreeOn (p : Prepared) (axis color : Nat) (x y : Nat → Bool) : Prop :=
  ∀ j, p.placement.variables[j]![axis]! = color → x j = y j

theorem linearPart_congr (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x y : Nat → Bool)
    (h : ∀ t ∈ i.terms, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId) :
    linearPart p eta axis remote i x = linearPart p eta axis remote i y := by
  have aux (ts : List LinearTerm) (acc : Poly)
      (h : ∀ t ∈ ts, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId) :
      ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc =
      ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && y t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc := by
    induction ts generalizing acc with
    | nil => rfl
    | cons t ts ih =>
      have ht : ∀ t ∈ ts, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId :=
        fun t ht hr => h t (by simp [ht]) hr
      simp only [List.foldl_cons]
      by_cases hr : (t.degree[axis]! != 0) = remote
      · rw [h t (by simp) hr]
        exact ih _ ht
      · have he : ((t.degree[axis]! != 0) == remote) = false := by
          exact Bool.eq_false_iff.mpr (fun h => hr (beq_iff_eq.mp h))
        rw [he]
        exact ih acc ht
  unfold linearPart
  dsimp only
  exact aux _ _ h

/-- Exact equality, stronger than coefficient equivalence, on the
    reader's cluster whenever the marker coordinates are faithful. -/
theorem linearPart_local (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x y : Nat → Bool)
    (hm : ∀ t ∈ i.terms, t.degree[axis]! = 0 ↔
      p.placement.variables[t.varId]![axis]! = p.placement.predicates[i.edge.1]![axis]!)
    (h : AgreeOn p axis p.placement.predicates[i.edge.1]![axis]! x y) :
    linearPart p eta axis false i x = linearPart p eta axis false i y := by
  apply linearPart_congr
  intro t ht hr
  apply h
  apply (hm t ht).mp
  simpa using hr

theorem linearPart_remote (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x y : Nat → Bool)
    (hm : ∀ t ∈ i.terms, t.degree[axis]! = 0 ↔
      p.placement.variables[t.varId]![axis]! = p.placement.predicates[i.edge.1]![axis]!)
    (hs : ∀ t ∈ i.terms,
      p.placement.variables[t.varId]![axis]! = p.placement.predicates[i.edge.1]![axis]! ∨
      p.placement.variables[t.varId]![axis]! = p.placement.variables[i.edge.2]![axis]!)
    (h : AgreeOn p axis p.placement.variables[i.edge.2]![axis]! x y) :
    linearPart p eta axis true i x = linearPart p eta axis true i y := by
  apply linearPart_congr
  intro t ht hr
  apply h
  rcases hs t ht with hlocal | hremote
  · have hz := (hm t ht).mpr hlocal
    simp [hz] at hr
  · exact hremote

theorem clausePart_congr (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x y : Nat → Bool)
    (h : ∀ z ∈ selected, z.1.edge.1 = row →
      linearPart p eta axis false z.1 x = linearPart p eta axis false z.1 y) :
    clausePart p eta axis row selected x = clausePart p eta axis row selected y := by
  unfold clausePart
  dsimp only
  have he : ((selected.filter fun e => e.1.edge.1 == row).map fun (i,b) =>
      if b then scalar (2*p.placement.k) (if i.positive then -1 else 1) else
        let l := linearPart p eta axis false i x
        if i.positive then add (scalar (2*p.placement.k) 1) (neg l) else l) =
      ((selected.filter fun e => e.1.edge.1 == row).map fun (i,b) =>
      if b then scalar (2*p.placement.k) (if i.positive then -1 else 1) else
        let l := linearPart p eta axis false i y
        if i.positive then add (scalar (2*p.placement.k) 1) (neg l) else l) := by
    apply List.map_congr_left
    rintro ⟨i,b⟩ hz
    have hh := List.mem_filter.mp hz
    have hl := h (i,b) hh.1 (beq_iff_eq.mp hh.2)
    change (if b then _ else if i.positive then add _ (neg (linearPart p eta axis false i x))
        else linearPart p eta axis false i x) =
      (if b then _ else if i.positive then add _ (neg (linearPart p eta axis false i y))
        else linearPart p eta axis false i y)
    rw [hl]
  rw [he]

#print axioms readBits_missing
#print axioms readBits_map
#print axioms readBits_roundtrip
#print axioms clusterVars_mem
#print axioms splitAssignment_mem
#print axioms join_split
#print axioms split_join
#print axioms linearPart_congr
#print axioms linearPart_local
#print axioms linearPart_remote
#print axioms clausePart_congr

end GIR.Counting
