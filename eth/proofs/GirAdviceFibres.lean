import GirConcreteLocality

/-! Exact split-side advice locality and compatibility of actual checks. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

structure AdviceSides (p : Prepared) : Prop where
  emptyKeys : ∀ b ∈ p.blocks, b = [] → p.keys = []
  sides : ∀ s bs, s::bs ∈ p.blocks → ∀ axis < 2*p.placement.k,
    s.labels.1[axis]! < p.placement.g ∧ s.labels.2[axis]! < p.placement.g ∧
    ∀ t ∈ s::bs, t.edge.2 < p.placement.variables.length ∧
      p.placement.variables[t.edge.2]![axis]! =
        (if t.mask[axis]! then s.labels.2[axis]! else s.labels.1[axis]!)

private theorem copies_nonempty (p : Placement) (b : List Slot) (hb : b ∈ copies p) :
    b ≠ [] := by
  unfold copies at hb
  obtain ⟨key,hkey,rfl⟩ := List.mem_map.mp hb
  obtain ⟨t,ht,he⟩ := List.mem_map.mp (List.mem_eraseDups.mp hkey)
  have hm : t ∈ p.slots.filter (fun s => copyKey s == key) :=
    List.mem_filter.mpr ⟨ht,beq_iff_eq.mpr he⟩
  intro h
  rw [h] at hm
  simp at hm

private theorem address_coord_bound (v : Address) (g k a : Nat)
    (h : v.length = 2*k ∧ ∀ c ∈ v, c < g) (ha : a < 2*k) : v[a]! < g := by
  have hi : a < v.length := by omega
  rw [getElem!_pos v a hi]
  exact h.2 _ (List.getElem_mem hi)

theorem place_advice_sides (g k n d : Nat) (f : Formula) (hg : 2 ≤ g) (hk : 0 < k)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    AdviceSides (prepare (place g k n (f.map (List.map Prod.fst))) d f) := by
  let rows := f.map (List.map Prod.fst)
  let q := place g k n rows
  let p := prepare q d f
  change AdviceSides p
  constructor
  · intro b hb he
    exact False.elim (copies_nonempty q b hb he)
  · intro s bs hb axis ha
    change s::bs ∈ copies q at hb
    change axis < 2*k at ha
    have hs : s ∈ s::bs := by simp
    have hedge (t : Slot) (ht : t ∈ s::bs) : t.edge ∈ edges rows := by
      rw [← place_edges g k n rows]
      exact List.mem_map.mpr ⟨t,(copies_cover_slot q t).mpr ⟨s::bs,hb,ht⟩,rfl⟩
    have hpair := pair_valid g (2*k) n rows (by omega) hv s.edge (hedge s hs)
    have hx : q.variables[s.edge.2]![axis]! < g :=
      address_coord_bound _ g k axis hpair.1 ha
    have hy : q.predicates[s.edge.1]![axis]! < g :=
      address_coord_bound _ g k axis hpair.2 ha
    have hcoord := occupied_side_coordinates g k n rows hg hk hv (s::bs) hb s s hs hs axis ha
    change q.variables[s.edge.2]![axis]! =
      (if s.mask[axis]! then s.labels.2[axis]! else s.labels.1[axis]!) ∧
      q.predicates[s.edge.1]![axis]! =
      (if s.mask[axis]! then s.labels.1[axis]! else s.labels.2[axis]!) at hcoord
    have hlabels : s.labels.1[axis]! < g ∧ s.labels.2[axis]! < g := by
      cases hm : s.mask[axis]! <;>
        simp only [hm,Bool.false_eq_true,ite_false,ite_true] at hcoord
      · exact ⟨hcoord.1 ▸ hx,hcoord.2 ▸ hy⟩
      · exact ⟨hcoord.2 ▸ hy,hcoord.1 ▸ hx⟩
    refine ⟨hlabels.1,hlabels.2,?_⟩
    intro t ht
    have hi := (edge_indices n rows hv t.edge (hedge t ht)).2
    have hl : p.placement.variables.length = n := by simp [p,prepare,q,place]
    refine ⟨by rw [hl]; exact hi,?_⟩
    exact (occupied_side_coordinates g k n rows hg hk hv (s::bs) hb s t hs ht axis ha).1

theorem direct_advice_sides (g k n : Nat) (f : Formula) :
    AdviceSides (directPrepared g k n f) := by
  constructor
  · intros; rfl
  · intro s bs hb
    simp [directPrepared] at hb

theorem scheduled_advice_sides (a b g n : Nat) (f : Formula)
    (hb : 0 < b) (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    AdviceSides (scheduledPrepared a b g n f) := by
  unfold scheduledPrepared
  dsimp only
  split
  · exact direct_advice_sides _ _ _ _
  · exact place_advice_sides _ _ _ _ _ hg (scheduled_k_pos b hb) hv

private theorem filter_members_congr (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filter_cons,he,ht]

/-- A side hint depends only on assignment values of slots it selects. -/
theorem hintVector_side_congr (keys : List Mask) (b : List Slot) (x y : Nat → Bool)
    (side : Slot → Bool)
    (h : ∀ t ∈ b, side t = true → x t.edge.2 = y t.edge.2) :
    hintVector keys b x side = hintVector keys b y side := by
  unfold hintVector
  apply List.map_congr_left
  intro u _
  have he : b.filter (fun t => side t && disjoint u t.mask && x t.edge.2) =
      b.filter (fun t => side t && disjoint u t.mask && y t.edge.2) := by
    apply filter_members_congr
    intro t ht
    cases hs : side t
    · simp only [hs,Bool.false_and]
    · rw [h t ht hs]
  rw [he]

theorem left_hint_local (p : Prepared) (h : AdviceSides p) (axis : Nat)
    (ha : axis < 2*p.placement.k) (s : Slot) (bs : List Slot) (hb : s::bs ∈ p.blocks)
    (x y : Nat → Bool) (hx : FiniteAgree p axis s.labels.1[axis]! x y) :
    hintVector p.keys (s::bs) x (fun t => !t.mask[axis]!) =
      hintVector p.keys (s::bs) y (fun t => !t.mask[axis]!) := by
  apply hintVector_side_congr
  intro t ht hm
  have he := (h.sides s bs hb axis ha).2.2 t ht
  apply hx t.edge.2 he.1
  have hb' : t.mask[axis]! = false := by
    cases hbit : t.mask[axis]! <;>
      simp only [hbit,Bool.not_true,Bool.not_false] at hm ⊢ <;> contradiction
  rw [he.2,hb']
  rfl

theorem right_hint_local (p : Prepared) (h : AdviceSides p) (axis : Nat)
    (ha : axis < 2*p.placement.k) (s : Slot) (bs : List Slot) (hb : s::bs ∈ p.blocks)
    (x y : Nat → Bool) (hx : FiniteAgree p axis s.labels.2[axis]! x y) :
    hintVector p.keys (s::bs) x (fun t => t.mask[axis]!) =
      hintVector p.keys (s::bs) y (fun t => t.mask[axis]!) := by
  apply hintVector_side_congr
  intro t ht hm
  have he := (h.sides s bs hb axis ha).2.2 t ht
  apply hx t.edge.2 he.1
  rw [he.2,hm]
  rfl

private theorem split_filter_length (xs : List α) (side keep : α → Bool) :
    (xs.filter keep).length =
      (xs.filter (fun t => !side t && keep t)).length +
      (xs.filter (fun t => side t && keep t)).length := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    cases hs : side t <;> cases hk : keep t <;>
      simp [List.filter_cons,hs,hk,ih] <;> omega

/-- The two actual hint vectors add to the full occupied advice vector. -/
theorem hintVector_split (keys : List Mask) (b : List Slot) (x : Nat → Bool) (axis : Nat) :
    List.zipWith (·+·) (hintVector keys b x (fun t => !t.mask[axis]!))
      (hintVector keys b x (fun t => t.mask[axis]!)) =
      hintVector keys b x (fun _ => true) := by
  induction keys with
  | nil => rfl
  | cons u keys ih =>
    simp only [hintVector,List.map_cons,List.zipWith_cons_cons]
    congr 1
    have h := split_filter_length b (fun t => t.mask[axis]!)
      (fun t => disjoint u t.mask && x t.edge.2)
    have hl : b.filter (fun t => !t.mask[axis]! && disjoint u t.mask && x t.edge.2) =
        b.filter (fun t => !t.mask[axis]! && (disjoint u t.mask && x t.edge.2)) := by
      apply filter_members_congr
      intro t _
      exact Bool.and_assoc _ _ _
    have hr : b.filter (fun t => t.mask[axis]! && disjoint u t.mask && x t.edge.2) =
        b.filter (fun t => t.mask[axis]! && (disjoint u t.mask && x t.edge.2)) := by
      apply filter_members_congr
      intro t _
      exact Bool.and_assoc _ _ _
    rw [hl,hr]
    simp only [Bool.true_and]
    omega

/-- The genuine partial advice vector in the exact block order. -/
def splitAdvice (p : Prepared) (axis : Nat) (x : Nat → Bool) : Hints :=
  p.blocks.map fun b => hintVector p.keys b x (fun t => !t.mask[axis]!)

private def blockCheck (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) (z : List Slot × Nat) : Bool :=
  match z.1.head? with
  | none => true
  | some s =>
    let l := s.labels.1[axis]!
    let r := s.labels.2[axis]!
    (color != l || hintVector p.keys z.1 x (fun t => !t.mask[axis]!) == gamma[z.2]!) &&
    (color != r || List.zipWith (·+·) gamma[z.2]!
      (hintVector p.keys z.1 x (fun t => t.mask[axis]!)) == eta[z.2]!)

private theorem localChecks_eq (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) :
    localChecks p eta gamma axis color x =
      p.blocks.zipIdx.all (blockCheck p eta gamma axis color x) := rfl

private theorem all_members_congr (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,List.all_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem bne_true {a b : Nat} (h : a ≠ b) : (a != b) = true := by
  have he : (a == b) = false := Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
  change (!(a == b)) = true
  rw [he]
  rfl

/-- Exact equality of the actual local advice checker under cluster-only agreement. -/
theorem localChecks_finite_congr (p : Prepared) (h : AdviceSides p)
    (eta gamma : Hints) (axis color : Nat) (ha : axis < 2*p.placement.k)
    (x y : Nat → Bool) (hx : FiniteAgree p axis color x y) :
    localChecks p eta gamma axis color x = localChecks p eta gamma axis color y := by
  rw [localChecks_eq,localChecks_eq]
  apply all_members_congr
  rintro ⟨b,j⟩ hz
  have hb := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
    (fun _ => (0 : Nat)) (b,j) hz).1
  cases b with
  | nil => rfl
  | cons s bs =>
    unfold blockCheck
    dsimp only [List.head?_cons]
    have hl : (color != s.labels.1[axis]! ||
        hintVector p.keys (s::bs) x (fun t => !t.mask[axis]!) == gamma[j]!) =
        (color != s.labels.1[axis]! ||
        hintVector p.keys (s::bs) y (fun t => !t.mask[axis]!) == gamma[j]!) := by
      by_cases hc : color = s.labels.1[axis]!
      · have hx' : FiniteAgree p axis s.labels.1[axis]! x y := hc ▸ hx
        rw [left_hint_local p h axis ha s bs hb x y hx']
      · rw [bne_true hc]
        rfl
    have hr : (color != s.labels.2[axis]! ||
        List.zipWith (·+·) gamma[j]!
          (hintVector p.keys (s::bs) x (fun t => t.mask[axis]!)) == eta[j]!) =
        (color != s.labels.2[axis]! ||
        List.zipWith (·+·) gamma[j]!
          (hintVector p.keys (s::bs) y (fun t => t.mask[axis]!)) == eta[j]!) := by
      by_cases hc : color = s.labels.2[axis]!
      · have hx' : FiniteAgree p axis s.labels.2[axis]! x y := hc ▸ hx
        rw [right_hint_local p h axis ha s bs hb x y hx']
      · rw [bne_true hc]
        rfl
    rw [hl,hr]

/-- All actual local checks accept the genuine full and partial advice. -/
theorem genuine_localChecks (p : Prepared) (axis color : Nat) (x : Nat → Bool) :
    localChecks p (preparedAdvice p x) (splitAdvice p axis x) axis color x = true := by
  rw [localChecks_eq]
  apply List.all_eq_true.mpr
  rintro ⟨b,j⟩ hz
  have hg := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
    (fun b => hintVector p.keys b x (fun t => !t.mask[axis]!)) (b,j) hz).2.2
  have he := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
    (fun b => hintVector p.keys b x (fun _ => true)) (b,j) hz).2.2
  change (splitAdvice p axis x)[j]! = _ at hg
  change (preparedAdvice p x)[j]! = _ at he
  cases b with
  | nil => rfl
  | cons s bs =>
    unfold blockCheck
    dsimp only [List.head?_cons]
    rw [hg,he,hintVector_split]
    simp only [BEq.rfl,Bool.or_true,Bool.and_self]

/-- Conversely, the checks at the two label colors force the unique
    partial and full advice entries for every nonempty occupied block. -/
theorem localChecks_force_block (p : Prepared) (h : AdviceSides p)
    (eta gamma : Hints) (axis : Nat) (ha : axis < 2*p.placement.k) (x : Nat → Bool)
    (hc : ∀ color < p.placement.g, localChecks p eta gamma axis color x = true)
    (s : Slot) (bs : List Slot) (j : Nat) (hz : (s::bs,j) ∈ p.blocks.zipIdx) :
    gamma[j]! = hintVector p.keys (s::bs) x (fun t => !t.mask[axis]!) ∧
    eta[j]! = hintVector p.keys (s::bs) x (fun _ => true) := by
  have hb := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
    (fun _ => (0 : Nat)) (s::bs,j) hz).1
  have hs := h.sides s bs hb axis ha
  have hl := hc s.labels.1[axis]! hs.1
  have hr := hc s.labels.2[axis]! hs.2.1
  rw [localChecks_eq] at hl hr
  have hl' := List.all_eq_true.mp hl (s::bs,j) hz
  have hr' := List.all_eq_true.mp hr (s::bs,j) hz
  unfold blockCheck at hl' hr'
  dsimp only [List.head?_cons] at hl' hr'
  have hleft := (Bool.and_eq_true_iff.mp hl').1
  have hright := (Bool.and_eq_true_iff.mp hr').2
  simp only [bne_self_eq_false,Bool.false_or] at hleft hright
  have hg := (beq_iff_eq.mp hleft).symm
  have he := (beq_iff_eq.mp hright).symm
  rw [hg,hintVector_split] at he
  exact ⟨hg,he⟩

#print axioms place_advice_sides
#print axioms direct_advice_sides
#print axioms scheduled_advice_sides
#print axioms hintVector_side_congr
#print axioms left_hint_local
#print axioms right_hint_local
#print axioms hintVector_split
#print axioms localChecks_finite_congr
#print axioms genuine_localChecks
#print axioms localChecks_force_block


/-- The public rectangular shape of an unpacked advice vector. -/
def HintsShape (p : Prepared) (eta : Hints) : Prop :=
  eta.length = p.blocks.length ∧ ∀ j < eta.length, eta[j]!.length = p.keys.length

private theorem hints_eq_of_entries (a b : Hints) (hl : a.length = b.length)
    (h : ∀ j < a.length, a[j]! = b[j]!) : a = b := by
  apply List.ext_getElem hl
  intro j ha hb
  have he := h j ha
  rw [getElem!_pos a j ha,getElem!_pos b j hb] at he
  exact he

/-- Correctly shaped full and split vectors are uniquely determined by
    all actual local checks, including the direct zero-width case. -/
theorem localChecks_iff_genuine (p : Prepared) (h : AdviceSides p)
    (eta gamma : Hints) (he : HintsShape p eta) (hg : HintsShape p gamma)
    (axis : Nat) (ha : axis < 2*p.placement.k) (x : Nat → Bool) :
    (∀ color < p.placement.g, localChecks p eta gamma axis color x = true) ↔
      eta = preparedAdvice p x ∧ gamma = splitAdvice p axis x := by
  constructor
  · intro hc
    have hentry (j : Nat) (hj : j < p.blocks.length) :
        eta[j]! = (preparedAdvice p x)[j]! ∧
        gamma[j]! = (splitAdvice p axis x)[j]! := by
      have hjz : j < p.blocks.zipIdx.length := by simpa using hj
      have hz : p.blocks.zipIdx[j] ∈ p.blocks.zipIdx := List.getElem_mem hjz
      rw [List.getElem_zipIdx] at hz
      simp only [Nat.zero_add] at hz
      have ha' := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
        (fun b => hintVector p.keys b x (fun _ => true)) (p.blocks[j],j) hz).2.2
      have hg' := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
        (fun b => hintVector p.keys b x (fun t => !t.mask[axis]!)) (p.blocks[j],j) hz).2.2
      change (preparedAdvice p x)[j]! = _ at ha'
      change (splitAdvice p axis x)[j]! = _ at hg'
      cases hb : p.blocks[j] with
      | nil =>
        have hm : p.blocks[j] ∈ p.blocks := List.getElem_mem hj
        rw [hb] at hm
        have hk := h.emptyKeys [] hm rfl
        have hel := he.2 j (by rw [he.1]; exact hj)
        have hgl := hg.2 j (by rw [hg.1]; exact hj)
        rw [hk] at hel hgl
        have he0 : eta[j]! = [] := List.length_eq_zero_iff.mp hel
        have hg0 : gamma[j]! = [] := List.length_eq_zero_iff.mp hgl
        rw [ha',hg',he0,hg0,hk]
        exact ⟨rfl,rfl⟩
      | cons s bs =>
        rw [hb] at hz
        have hh := localChecks_force_block p h eta gamma axis ha x hc s bs j hz
        rw [ha',hg',hb]
        exact ⟨hh.2,hh.1⟩
    have hal : (preparedAdvice p x).length = p.blocks.length := by simp [preparedAdvice]
    have hgl : (splitAdvice p axis x).length = p.blocks.length := by simp [splitAdvice]
    refine ⟨hints_eq_of_entries _ _ (he.1.trans hal.symm) ?_,
      hints_eq_of_entries _ _ (hg.1.trans hgl.symm) ?_⟩
    · intro j hj
      exact (hentry j (by rw [← he.1]; exact hj)).1
    · intro j hj
      exact (hentry j (by rw [← hg.1]; exact hj)).2
  · rintro ⟨rfl,rfl⟩ color _
    exact genuine_localChecks p axis color x

#print axioms localChecks_iff_genuine

end GIR.Counting
