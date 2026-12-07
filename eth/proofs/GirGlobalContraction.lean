import GirAssignmentEnumeration

/-! Reindex the actual cluster contraction over global assignments.
    The expanded lists in this module are proof-only specifications. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

/-- The actual cluster factor before summing its local assignments. -/
def checkedFactor (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) : Poly :=
  if localChecks p eta gamma axis color x then
    let rows := (List.range p.placement.predicates.length).filter fun i =>
      p.placement.predicates[i]![axis]! == color
    let remotes := selected.filter fun (i,b) => b &&
      p.placement.variables[i.edge.2]![axis]! == color
    product (2*p.placement.k)
      (rows.map (fun i => clausePart p eta axis i selected x) ++
        remotes.map (fun (i,_) => linearPart p eta axis true i x))
  else []

theorem clusterContributions_map (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) :
    clusterContributions p eta gamma axis color selected =
      (words (clusterVars p axis color).length).map (fun bits =>
        checkedFactor p eta gamma axis color selected
          (readBits (clusterVars p axis color) bits)) := rfl

private theorem zip_mem_left (xs : List α) (ys : List β) (z : α × β)
    (h : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at h
      rcases h with he | ht
      · rw [he]; simp
      · exact List.mem_cons_of_mem _ (ih ys ht)

/-- All three kinds of factors in the actual cluster computation are local. -/
theorem checkedFactor_congr (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true) (had : AdviceSides p)
    (eta gamma : Hints) (axis color : Nat) (ha : axis < 2*p.placement.k)
    (selection : Mask) (x y : Nat → Bool) (hx : FiniteAgree p axis color x y) :
    checkedFactor p eta gamma axis color (p.incidences.zip selection) x =
      checkedFactor p eta gamma axis color (p.incidences.zip selection) y := by
  let selected := p.incidences.zip selection
  have hi : ∀ z ∈ selected, z.1 ∈ p.incidences :=
    fun z hz => zip_mem_left _ _ z hz
  unfold checkedFactor
  rw [localChecks_finite_congr p had eta gamma axis color ha x y hx]
  by_cases hc : localChecks p eta gamma axis color y
  · simp only [hc,ite_true]
    have hl : ((List.range p.placement.predicates.length).filter
        fun i => p.placement.predicates[i]![axis]! == color).map
          (fun i => clausePart p eta axis i selected x) =
        ((List.range p.placement.predicates.length).filter
        fun i => p.placement.predicates[i]![axis]! == color).map
          (fun i => clausePart p eta axis i selected y) := by
      apply List.map_congr_left
      intro i hi'
      have he := beq_iff_eq.mp (List.mem_filter.mp hi').2
      apply finite_clause_local p n m h eta axis i ha selected hi x y
      rw [he]
      exact hx
    have hr : (selected.filter fun (i,b) => b &&
        p.placement.variables[i.edge.2]![axis]! == color).map
          (fun (i,_) => linearPart p eta axis true i x) =
        (selected.filter fun (i,b) => b &&
        p.placement.variables[i.edge.2]![axis]! == color).map
          (fun (i,_) => linearPart p eta axis true i y) := by
      apply List.map_congr_left
      rintro ⟨i,b⟩ hz
      have hh := List.mem_filter.mp hz
      have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh.2).2
      change linearPart p eta axis true i x = linearPart p eta axis true i y
      apply finite_remote_linear p n m cap h hs eta axis ha i (hi _ hh.1) x y
      rw [he]
      exact hx
    change product (2*p.placement.k) (_ ++ _) = product (2*p.placement.k) (_ ++ _)
    rw [hl,hr]
  · simp [hc]

/-- Label the expanded products by the actual tuple of chosen words. -/
theorem expandProducts_choices (cs : List α) (dom : α → List β)
    (f : α → β → Poly) (acc : Poly) :
    expandProducts acc (cs.map fun c => (dom c).map (f c)) =
      (choiceWords (cs.map dom)).map
        (fun bs => (List.zipWith f cs bs).foldl mul acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,expandProducts,choiceWords,List.flatMap_map,List.map_flatMap]
    apply congrArg (fun g => (dom c).flatMap g)
    funext b
    rw [ih,List.map_map]
    rfl

def globalChecked (p : Prepared) (eta gamma : Hints) (axis : Nat)
    (selection : Mask) (x : Nat → Bool) : Poly :=
  product (2*p.placement.k) ((List.range p.placement.g).map fun color =>
    checkedFactor p eta gamma axis color (p.incidences.zip selection) x)

private theorem zipWith_range_map {α β : Type} [Inhabited α] (n : Nat)
    (bs : List α) (f : Nat → α → β) (hl : bs.length = n) :
    List.zipWith f (List.range n) bs = (List.range n).map (fun c => f c bs[c]!) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    have hidx : i < n := by simpa using hj
    simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range]
    rw [getElem!_pos bs i (by omega)]

/-- Reconstructing a global word preserves the local contribution exactly. -/
theorem tuple_product_global (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true) (had : AdviceSides p)
    (eta gamma : Hints) (axis : Nat) (ha : axis < 2*p.placement.k)
    (selection : Mask) (bs : List Mask) (hb : bs ∈ assignmentChoices p axis) :
    (List.zipWith (fun color bits =>
      checkedFactor p eta gamma axis color (p.incidences.zip selection)
        (readBits (clusterVars p axis color) bits))
      (List.range p.placement.g) bs).foldl mul (scalar (2*p.placement.k) 1) =
      globalChecked p eta gamma axis selection (wordAssignment p (joinedWord p axis bs)) := by
  rw [zipWith_range_map _ _ _ (assignmentChoices_length p axis bs hb)]
  unfold globalChecked product
  have he : (List.range p.placement.g).map (fun color =>
      checkedFactor p eta gamma axis color (p.incidences.zip selection)
        (readBits (clusterVars p axis color) bs[color]!)) =
      (List.range p.placement.g).map (fun color =>
        checkedFactor p eta gamma axis color (p.incidences.zip selection)
          (wordAssignment p (joinedWord p axis bs))) := by
    apply List.map_congr_left
    intro color _
    apply checkedFactor_congr p n m cap h hs had eta gamma axis color ha selection
    intro j hj hc
    have hjoin := join_agrees p axis color (fun c => bs[c]!) j hj hc
    have hw : wordAssignment p (joinedWord p axis bs) j =
        joinAssignment p axis (fun c => bs[c]!) j := by
      unfold wordAssignment joinedWord globalWord
      exact readBits_map _ _ _ (List.mem_range.mpr hj)
    exact hjoin.symm.trans hw.symm
  rw [he]

private theorem perm_int_sum (xs ys : List Int) (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h h' ih ih' => exact ih.trans ih'

/-- The actual contract equals the owned contribution summed over every
    global Boolean word, with all local checks still present. -/
theorem contract_global (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true) (had : AdviceSides p)
    (eta gamma : Hints) (axis : Nat) (ha : axis < 2*p.placement.k) (selection : Mask) :
    contract p eta gamma axis cap selection =
      ((words p.placement.variables.length).map (fun w =>
        ownedSum cap axis (globalChecked p eta gamma axis selection
          (wordAssignment p w)))).sum := by
  rw [contract_cartesian]
  have he : (List.range p.placement.g).map (fun color =>
      clusterContributions p eta gamma axis color (p.incidences.zip selection)) =
      (List.range p.placement.g).map (fun color =>
        (words (clusterVars p axis color).length).map (fun bits =>
          checkedFactor p eta gamma axis color (p.incidences.zip selection)
            (readBits (clusterVars p axis color) bits))) := by
    apply List.map_congr_left
    intro c _
    exact clusterContributions_map p eta gamma axis c (p.incidences.zip selection)
  rw [he,expandProducts_choices,List.map_map]
  have hh : (choiceWords ((List.range p.placement.g).map fun c =>
      words (clusterVars p axis c).length)).map (fun bs =>
        ownedSum cap axis ((List.zipWith (fun color bits =>
          checkedFactor p eta gamma axis color (p.incidences.zip selection)
            (readBits (clusterVars p axis color) bits))
          (List.range p.placement.g) bs).foldl mul (scalar (2*p.placement.k) 1))) =
      (assignmentChoices p axis).map (fun bs =>
        ownedSum cap axis (globalChecked p eta gamma axis selection
          (wordAssignment p (joinedWord p axis bs)))) := by
    apply List.map_congr_left
    intro bs hb
    rw [tuple_product_global p n m cap h hs had eta gamma axis ha selection bs hb]
  rw [hh]
  have hp := (assignment_enumeration_perm p n m h axis ha).map (fun w =>
    ownedSum cap axis (globalChecked p eta gamma axis selection (wordAssignment p w)))
  rw [List.map_map] at hp
  exact perm_int_sum _ _ hp

#print axioms clusterContributions_map
#print axioms checkedFactor_congr
#print axioms expandProducts_choices
#print axioms tuple_product_global
#print axioms contract_global


/-- Ignore advice checks only in the mathematical specification. -/
def uncheckedFactor (p : Prepared) (eta : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) : Poly :=
  let rows := (List.range p.placement.predicates.length).filter fun i =>
    p.placement.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    p.placement.variables[i.edge.2]![axis]! == color
  product (2*p.placement.k)
    (rows.map (fun i => clausePart p eta axis i selected x) ++
      remotes.map (fun (i,_) => linearPart p eta axis true i x))

def globalUnchecked (p : Prepared) (eta : Hints) (axis : Nat)
    (selection : Mask) (x : Nat → Bool) : Poly :=
  product (2*p.placement.k) ((List.range p.placement.g).map fun c =>
    uncheckedFactor p eta axis c (p.incidences.zip selection) x)

private theorem mul_nil_right (p : Poly) : mul p [] = [] := by
  unfold mul
  induction p with
  | nil => rfl
  | cons t ts ih =>
    exact ih

private theorem fold_mul_zero (ps : List Poly) : ps.foldl mul [] = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

private theorem checked_product (cs : List α) (test : α → Bool)
    (f : α → Poly) (acc : Poly) :
    (cs.map (fun c => if test c then f c else [])).foldl mul acc =
      if cs.all test then (cs.map f).foldl mul acc else [] := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.foldl_cons,List.all_cons]
    cases hc : test c
    · simp only [hc,Bool.false_and,Bool.false_eq_true,ite_false]
      rw [mul_nil_right,fold_mul_zero]
    · simp only [hc,Bool.true_and,ite_true]
      exact ih _

/-- A rejected cluster annihilates the whole global product; otherwise
    the factors are exactly the unchecked factors. -/
theorem globalChecked_gate (p : Prepared) (eta gamma : Hints) (axis : Nat)
    (selection : Mask) (x : Nat → Bool) :
    globalChecked p eta gamma axis selection x =
      if (List.range p.placement.g).all (fun color => localChecks p eta gamma axis color x)
      then globalUnchecked p eta axis selection x else [] := by
  unfold globalChecked globalUnchecked product
  exact checked_product _ _ _ _

/-- On actual enumerated advice, only the unique genuine pair contributes. -/
theorem globalChecked_fibre (p : Prepared) (h : AdviceSides p)
    (eta gamma : Hints) (he : eta ∈ adviceChoices p) (hg : gamma ∈ adviceChoices p)
    (axis : Nat) (ha : axis < 2*p.placement.k) (selection : Mask) (x : Nat → Bool) :
    globalChecked p eta gamma axis selection x =
      if eta = preparedAdvice p x ∧ gamma = splitAdvice p axis x
      then globalUnchecked p (preparedAdvice p x) axis selection x else [] := by
  rw [globalChecked_gate]
  by_cases hc : (List.range p.placement.g).all
      (fun color => localChecks p eta gamma axis color x) = true
  · obtain ⟨rfl,rfl⟩ := (enumerated_checks_iff p h eta gamma he hg axis ha x).mp hc
    simp [hc]
  · have hn : ¬(eta = preparedAdvice p x ∧ gamma = splitAdvice p axis x) :=
      fun hh => hc ((enumerated_checks_iff p h eta gamma he hg axis ha x).mpr hh)
    simp [hc,hn]

#print axioms globalChecked_gate
#print axioms globalChecked_fibre

end GIR.Counting
