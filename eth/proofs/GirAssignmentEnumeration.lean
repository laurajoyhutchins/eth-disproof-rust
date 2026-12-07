import GirAdviceEnumeration

/-! Exact local/global enumeration bijection, including empty clusters.
    These enumeration lists are proof specifications, not runtime changes. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

theorem choiceWords_get {α : Type} [Inhabited α] (ds : List (List α))
    (w : List α) (hw : w ∈ choiceWords ds) (i : Nat) (hi : i < ds.length) :
    w[i]! ∈ ds[i]! := by
  induction ds generalizing w i with
  | nil => simp at hi
  | cons d ds ih =>
    cases w with
    | nil =>
      have h := choiceWords_length _ _ hw
      simp at h
    | cons v w =>
      have hh := (mem_choiceWords_cons d ds v w).mp hw
      cases i with
      | zero => simpa using hh.1
      | succ i =>
        simpa using ih w hh.2 i (by simpa using hi)

theorem choiceWords_map_mem (cs : List α) (dom : α → List β) (f : α → β)
    (h : ∀ c ∈ cs, f c ∈ dom c) :
    cs.map f ∈ choiceWords (cs.map dom) := by
  induction cs with
  | nil => simp [choiceWords]
  | cons c cs ih =>
    exact (mem_choiceWords_cons _ _ _ _).mpr
      ⟨h c (by simp),ih (fun v hv => h v (by simp [hv]))⟩

theorem get_range_map {α : Type} [Inhabited α] (n i : Nat) (f : Nat → α)
    (hi : i < n) : ((List.range n).map f)[i]! = f i := by
  have hm : i < ((List.range n).map f).length := by simpa using hi
  rw [getElem!_pos _ i hm,List.getElem_map,List.getElem_range]

/-- Domains in exactly the cluster order used by contract. -/
def assignmentDomains (p : Prepared) (axis : Nat) : List (List Mask) :=
  (List.range p.placement.g).map fun c => words (clusterVars p axis c).length

def assignmentChoices (p : Prepared) (axis : Nat) : List (List Mask) :=
  choiceWords (assignmentDomains p axis)

def globalWord (p : Prepared) (x : Nat → Bool) : Mask :=
  (List.range p.placement.variables.length).map x

def wordAssignment (p : Prepared) (w : Mask) : Nat → Bool :=
  readBits (List.range p.placement.variables.length) w

def splitWord (p : Prepared) (axis : Nat) (w : Mask) : List Mask :=
  (List.range p.placement.g).map (splitAssignment p axis (wordAssignment p w))

def joinedWord (p : Prepared) (axis : Nat) (bs : List Mask) : Mask :=
  globalWord p (joinAssignment p axis (fun c => bs[c]!))

theorem assignmentChoices_length (p : Prepared) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ assignmentChoices p axis) : bs.length = p.placement.g := by
  have h := choiceWords_length _ _ hb
  simpa [assignmentDomains] using h

theorem assignmentChoices_word (p : Prepared) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ assignmentChoices p axis) (c : Nat) (hc : c < p.placement.g) :
    bs[c]! ∈ words (clusterVars p axis c).length := by
  have hd : c < (assignmentDomains p axis).length := by
    simpa [assignmentDomains] using hc
  have hh := choiceWords_get (assignmentDomains p axis) bs hb c hd
  unfold assignmentDomains at hh
  rw [get_range_map _ _ _ hc] at hh
  exact hh

theorem assignmentChoices_nodup (p : Prepared) (axis : Nat) :
    (assignmentChoices p axis).Nodup := by
  apply choiceWords_nodup
  intro d hd
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
  exact words_nodup _

theorem splitWord_mem (p : Prepared) (axis : Nat) (w : Mask) :
    splitWord p axis w ∈ assignmentChoices p axis := by
  apply choiceWords_map_mem
  intro c _
  exact splitAssignment_mem p axis c (wordAssignment p w)

theorem joinedWord_mem (p : Prepared) (axis : Nat) (bs : List Mask) :
    joinedWord p axis bs ∈ words p.placement.variables.length := by
  rw [mem_words]
  simp [joinedWord,globalWord]

/-- Every global coordinate survives a round trip through the actual
    cluster enumeration, using only the concrete finite-color receipt. -/
theorem joined_splitWord (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (axis : Nat) (ha : axis < 2*p.placement.k) (w : Mask)
    (hw : w ∈ words p.placement.variables.length) :
    joinedWord p axis (splitWord p axis w) = w := by
  let x := wordAssignment p w
  have he : joinedWord p axis (splitWord p axis w) = globalWord p x := by
    unfold joinedWord globalWord
    apply List.map_congr_left
    intro j hj
    have hidx := List.mem_range.mp hj
    have hc := finite_color_bound p n m h j axis hidx ha
    unfold joinAssignment splitWord
    dsimp only
    rw [get_range_map _ _ _ hc]
    change joinAssignment p axis (splitAssignment p axis x) j = x j
    exact join_split p axis j x hidx
  rw [he]
  exact readBits_roundtrip _ _ List.nodup_range (by
    simpa using (mem_words _ _).mp hw)

/-- Every enumerated local tuple survives the reverse round trip. -/
theorem split_joinedWord (p : Prepared) (axis : Nat) (bs : List Mask)
    (hb : bs ∈ assignmentChoices p axis) :
    splitWord p axis (joinedWord p axis bs) = bs := by
  let x := joinAssignment p axis (fun c => bs[c]!)
  have he : splitWord p axis (joinedWord p axis bs) =
      (List.range p.placement.g).map (splitAssignment p axis x) := by
    unfold splitWord
    apply List.map_congr_left
    intro c _
    unfold splitAssignment wordAssignment joinedWord globalWord
    apply List.map_congr_left
    intro j hj
    have hi := (clusterVars_mem p axis c j).mp hj
    exact readBits_map _ _ _ (List.mem_range.mpr hi.1)
  rw [he]
  have hl := assignmentChoices_length p axis bs hb
  apply List.ext_getElem (by simp [hl])
  intro c hc hc'
  have hcolor : c < p.placement.g := by simpa using hc
  rw [← getElem!_pos _ c hc, get_range_map _ _ _ hcolor,
    ← getElem!_pos bs c hc']
  exact split_join p axis c (fun c => bs[c]!) (assignmentChoices_word p axis bs hb c hcolor)

private theorem nodup_map_inj (xs : List α) (f : α → β) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    have hh := List.nodup_cons.mp hn
    refine ⟨?_,ih hh.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact hh.1 ((hi y (by simp [hy]) x (by simp) he) ▸ hy)

theorem joinedWords_nodup (p : Prepared) (axis : Nat) :
    ((assignmentChoices p axis).map (joinedWord p axis)).Nodup := by
  apply nodup_map_inj _ _ (assignmentChoices_nodup p axis)
  intro a ha b hb he
  have h := congrArg (splitWord p axis) he
  rw [split_joinedWord p axis a ha,split_joinedWord p axis b hb] at h
  exact h

theorem joinedWords_mem (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (axis : Nat) (ha : axis < 2*p.placement.k) (w : Mask) :
    w ∈ (assignmentChoices p axis).map (joinedWord p axis) ↔
      w ∈ words p.placement.variables.length := by
  constructor
  · intro hw
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hw
    exact joinedWord_mem p axis bs
  · intro hw
    exact List.mem_map.mpr ⟨splitWord p axis w,splitWord_mem p axis w,
      joined_splitWord p n m h axis ha w hw⟩

/-- Full enumeration equivalence, not just an equality of cardinalities.
    Every global word occurs exactly once in the joined tuple list. -/
theorem assignment_enumeration_perm (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (axis : Nat) (ha : axis < 2*p.placement.k) :
    ((assignmentChoices p axis).map (joinedWord p axis)).Perm
      (words p.placement.variables.length) := by
  apply List.perm_iff_count.mpr
  intro w
  rw [List.count_eq_countP,List.count_eq_countP]
  have hm := joinedWords_mem p n m h axis ha w
  by_cases hw : w ∈ words p.placement.variables.length
  · rw [countP_single_of_nodup _ _ (joinedWords_nodup p axis) (hm.mpr hw),
      countP_single_of_nodup _ _ (words_nodup _) hw]
  · have hz (xs : List Mask) (hn : w ∉ xs) :
        xs.countP (fun v => v == w) = 0 := by
      apply List.countP_eq_zero.mpr
      intro v hv he
      exact hn ((beq_iff_eq.mp he) ▸ hv)
    rw [hz _ (fun ht => hw (hm.mp ht)),hz _ hw]

theorem scheduled_assignment_perm (a b g n : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (axis : Nat) (ha : axis < 2*(scheduledPrepared a b g n f).placement.k) :
    let p := scheduledPrepared a b g n f
    ((assignmentChoices p axis).map (joinedWord p axis)).Perm (words n) := by
  let p := scheduledPrepared a b g n f
  have h := scheduled_finite_locality a b g n f hg hv
  change ((assignmentChoices p axis).map (joinedWord p axis)).Perm (words n)
  rw [← h.lengths.1]
  exact assignment_enumeration_perm p n f.length h axis ha

#print axioms choiceWords_get
#print axioms choiceWords_map_mem
#print axioms assignmentChoices_word
#print axioms assignmentChoices_nodup
#print axioms joined_splitWord
#print axioms split_joinedWord
#print axioms joinedWords_nodup
#print axioms joinedWords_mem
#print axioms assignment_enumeration_perm
#print axioms scheduled_assignment_perm

end GIR.Counting
