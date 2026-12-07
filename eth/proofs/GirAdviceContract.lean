import GirSmallInstance

/-! Integer-linear advice and exact recovery on the actual prepared scheme. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

/-- Integer extension of the actual occupied-slot hint. -/
def integerHint (b : List Slot) (u : Mask) (x : Nat → Int) : Int :=
  (b.map fun s => if disjoint u s.mask then x s.edge.2 else 0).sum

theorem integerHint_linear (b : List Slot) (u : Mask) (x y : Nat → Int) (z : Int) :
    integerHint b u (fun j => x j + z*y j) =
      integerHint b u x + z*integerHint b u y := by
  induction b with
  | nil => simp [integerHint]
  | cons s b ih =>
    simp only [integerHint,List.map_cons,List.sum_cons] at *
    rw [ih,Int.mul_add]
    cases h : disjoint u s.mask <;> simp [h] <;> omega

theorem integerHint_bool (b : List Slot) (u : Mask) (x : Nat → Bool) :
    integerHint b u (fun j => if x j then 1 else 0) =
      ((b.filter fun s => disjoint u s.mask && x s.edge.2).length : Int) := by
  rw [GIR.Occupied.count_indicator]
  unfold integerHint
  congr 1
  apply List.map_congr_left
  intro t _
  cases h : disjoint u t.mask <;> cases hx : x t.edge.2 <;> simp [h,hx]

/-- The sum depends only on the occupied variables in the block. -/
theorem integerHint_congr (b : List Slot) (u : Mask) (x y : Nat → Int)
    (h : ∀ s ∈ b, x s.edge.2 = y s.edge.2) :
    integerHint b u x = integerHint b u y := by
  unfold integerHint
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [h s hs]

theorem integerHint_two_local (g k n : Nat) (rows : List (List Nat))
    (hg : 2 ≤ g) (hk : 0 < k) (hv : validGraph n rows = true)
    (c : List Slot) (hc : c ∈ copies (place g k n rows)) (a : Nat) (ha : a < 2*k) :
    ∃ l r : Nat, l < g ∧ r < g ∧
      ∀ (u : Mask) (x y : Nat → Int),
        (∀ j, (place g k n rows).variables[j]![a]! = l ∨
          (place g k n rows).variables[j]![a]! = r → x j = y j) →
        integerHint c u x = integerHint c u y := by
  cases c with
  | nil => exact ⟨0,0,by omega,by omega,by intros; rfl⟩
  | cons s c =>
    let p := place g k n rows
    have hs : s ∈ p.slots := by
      unfold copies at hc
      obtain ⟨key,_,he⟩ := List.mem_map.mp hc
      have h : s ∈ p.slots.filter (fun t => copyKey t == key) := by
        change s ∈ (place g k n rows).slots.filter (fun t => copyKey t == key)
        rw [he]; simp
      exact (List.mem_filter.mp h).1
    have he : s.edge ∈ edges rows := by
      rw [← place_edges g k n rows]
      exact List.mem_map.mpr ⟨s,hs,rfl⟩
    have hcol := pair_valid g (2*k) n rows (by omega) hv s.edge he
    have hlt (v : Address) (h : v.length = 2*k) (hr : ∀ t ∈ v, t < g) :
        v[a]! < g := by
      have hidx : a < v.length := by omega
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hidx]
      simp only [Option.getD_some]
      exact hr _ (List.getElem_mem hidx)
    refine ⟨p.predicates[s.edge.1]![a]!,p.variables[s.edge.2]![a]!,
      hlt _ hcol.2.1 hcol.2.2,hlt _ hcol.1.1 hcol.1.2,?_⟩
    intro u x y h
    apply integerHint_congr
    intro t ht
    exact h t.edge.2 (occupied_slot_two_colors g k n rows hg hk hv
      (s::c) hc s t (by simp) ht a ha)

/-- Actual lookup is linear on equal-shaped advice vectors. -/
theorem lookup_linear (keys : List Mask) (a b : List Int) (z : Int) (u : Mask)
    (h : a.length = b.length) :
    lookup keys (List.zipWith (fun x y => x+z*y) a b) u =
      lookup keys a u + z*lookup keys b u := by
  induction keys generalizing a b with
  | nil => simp [lookup]
  | cons key keys ih =>
    cases a with
    | nil => cases b <;> simp_all [lookup]
    | cons x a =>
      cases b with
      | nil => simp at h
      | cons y b =>
        have hh : a.length = b.length := by simpa using h
        by_cases he : key = u
        · simp [lookup,he]
        · simp [lookup,he,ih a b hh]

theorem constant_linear (s : Mask) (d : Nat) (f g : Mask → Int) (z : Int) :
    GIR.Linear.constant s d (fun u => f u + z*g u) =
      GIR.Linear.constant s d f + z*GIR.Linear.constant s d g := by
  unfold GIR.Linear.constant
  rw [show (fun u => if weight u ≤ d then f u+z*g u else 0) =
      (fun u => (if weight u ≤ d then f u else 0) +
        (if weight u ≤ d then g u else 0)*z) from by
      funext u; by_cases h : weight u ≤ d <;> simp [h,Int.mul_comm]]
  rw [fold_add,GIR.Linear.fold_mul,Int.mul_comm]

theorem adviceTerm_linear (keys : List Mask) (s : Mask) (d : Nat)
    (a b : List Int) (z : Int) (h : a.length = b.length) :
    GIR.Linear.constant s d (lookup keys (List.zipWith (fun x y => x+z*y) a b)) =
      GIR.Linear.constant s d (lookup keys a) + z*GIR.Linear.constant s d (lookup keys b) := by
  rw [show lookup keys (List.zipWith (fun x y => x+z*y) a b) =
      (fun u => lookup keys a u + z*lookup keys b u) from
      funext (fun u => lookup_linear keys a b z u h)]
  exact constant_linear s d _ _ z

/-- Integer hints in exactly the occupied-block order used by prepare. -/
def integerAdvice (p : Prepared) (x : Nat → Int) : Hints :=
  p.blocks.map fun b => p.keys.map fun u => integerHint b u x

theorem integerAdvice_bool (p : Prepared) (x : Nat → Bool) :
    integerAdvice p (fun j => if x j then 1 else 0) = preparedAdvice p x := by
  unfold integerAdvice preparedAdvice
  apply List.map_congr_left
  intro b _
  unfold hintVector
  apply List.map_congr_left
  intro u _
  simpa using integerHint_bool b u x

theorem hintAt_integer (b : List Slot) (u : Mask) (x : Nat → Int)
    (hn : (b.map Slot.mask).Nodup) :
    hintAt (b.map Slot.mask) (GIR.Occupied.read Slot.mask (fun s => x s.edge.2) b) u =
      integerHint b u x := by
  unfold hintAt integerHint
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def]
  rw [GIR.Occupied.read_present _ _ _ _ hn ht]

theorem integer_recover_occupied (b : List Slot) (s : Slot) (d : Nat) (x : Nat → Int)
    (hn : (b.map Slot.mask).Nodup) (hs : s ∈ b)
    (hw : ∀ t ∈ b, s.mask.length = t.mask.length ∧ weight s.mask = weight t.mask) :
    GIR.Linear.constant s.mask d (fun u => integerHint b u x) +
      (b.map fun t => GIR.Linear.coefficient s.mask t.mask d * x t.edge.2).sum =
      x s.edge.2 := by
  have hh := GIR.Linear.recover_linear (b.map Slot.mask) s.mask d
    (GIR.Occupied.read Slot.mask (fun t => x t.edge.2) b)
    hn (List.mem_map.mpr ⟨s,hs,rfl⟩) (by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact hw v hv)
  rw [GIR.Occupied.read_sum _ _ _ _ hn,GIR.Occupied.read_present _ _ _ _ hn hs] at hh
  have he : hintAt (b.map Slot.mask) (GIR.Occupied.read Slot.mask (fun t => x t.edge.2) b) =
      (fun u => integerHint b u x) := funext (fun u => hintAt_integer b u x hn)
  rw [he] at hh
  exact hh

theorem integer_lookup (k d : Nat) (s : Slot) (b : List Slot)
    (x : Nat → Int) (hs : s.mask.length = 2*k) :
    GIR.Linear.constant s.mask d
      (lookup (hintKeys (2*k) d) ((hintKeys (2*k) d).map fun u => integerHint b u x)) =
    GIR.Linear.constant s.mask d (fun u => integerHint b u x) := by
  unfold GIR.Linear.constant
  apply fold_congr
  intro u hu
  by_cases h : weight u ≤ d
  · simp only [h,ite_true]
    apply lookup_mapped
    exact (mem_hintKeys _ _ _).mpr ⟨(subset_length u s.mask hu).trans hs,h⟩
  · simp [h]

theorem integerTerms_sum (p : Placement) (d : Nat) (b : List Slot) (s : Slot)
    (x : Nat → Int) :
    ((occupiedTerms p d b s).map fun t => t.coefficient*x t.varId).sum =
      (b.map fun t => GIR.Linear.coefficient s.mask t.mask d*x t.edge.2).sum := by
  unfold occupiedTerms
  have h := GIR.Occupied.filterMap_zero_sum b
    (fun t => GIR.Linear.coefficient s.mask t.mask d)
    (fun t => (⟨t.edge.2,GIR.Linear.coefficient s.mask t.mask d,
      mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]!⟩ : LinearTerm))
    (fun t => t.coefficient*x t.varId) (by intro t hz; simp [hz])
  simpa only [beq_iff_eq] using h

/-- Integer decoder extends the exact runtime scalar expression. -/
def integerDecode (p : Prepared) (i : Incidence) (eta : Hints) (x : Nat → Int) : Int :=
  GIR.Linear.constant i.mask p.d (lookup p.keys eta[i.copy]!) +
    (i.terms.map fun t => t.coefficient*x t.varId).sum

theorem integerDecode_bool (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x : Nat → Bool) :
    integerDecode p i eta (fun j => if x j then 1 else 0) =
      atOne (linearPart p eta axis false i x) + atOne (linearPart p eta axis true i x) := by
  rw [linearParts_atOne]
  unfold integerDecode
  congr 1
  congr 1
  apply List.map_congr_left
  intro t _
  cases h : x t.varId <;> simp [h]

theorem prepare_integer_recover (g k n d : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) (x : Nat → Int) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∀ i ∈ p.incidences, integerDecode p i (integerAdvice p x) x = x i.edge.2 := by
  let rows := f.map (List.map Prod.fst)
  let p := place g k n rows
  let prep := prepare p d f
  change ∀ i ∈ prep.incidences, integerDecode prep i (integerAdvice prep x) x = x i.edge.2
  intro i hi
  have hi' : i ∈ (copies p).zipIdx.flatMap
      (fun z => z.1.map (preparedSlot p d f z.2 z.1)) := hi
  obtain ⟨b,hb,j,_hj,s,hs,he,had⟩ := GIR.IndexedBlocks.flatMap_origin (copies p)
    (preparedSlot p d f) (fun c => prep.keys.map fun u => integerHint c u x) i hi'
  have hm (t : Slot) (ht : t ∈ b) : t.mask.length = 2*k ∧ weight t.mask = k := by
    have hc := hb
    unfold copies at hc
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hc
    exact (mem_addresses _ _).mp
      (place_mask_mem g k n rows t (List.mem_filter.mp ht).1)
  have hn := place_collision_free g k n rows hg hv b hb
  have hw : ∀ t ∈ b, s.mask.length = t.mask.length ∧ weight s.mask = weight t.mask := by
    intro t ht
    exact ⟨(hm s hs).1.trans (hm t ht).1.symm,(hm s hs).2.trans (hm t ht).2.symm⟩
  have hmask : i.mask = s.mask := by rw [he]; rfl
  have hterms : i.terms = occupiedTerms p d b s := by rw [he]; rfl
  have ha : (integerAdvice prep x)[i.copy]! = prep.keys.map (fun u => integerHint b u x) := by
    rw [he]
    exact had
  have hkeys : prep.keys = hintKeys (2*k) d := rfl
  have hd : prep.d = d := rfl
  have hedge : i.edge = s.edge := by rw [he]; rfl
  unfold integerDecode
  rw [hmask,hterms,ha,hkeys,hd,integerTerms_sum,integer_lookup _ _ _ _ _ (hm s hs).1,hedge]
  exact integer_recover_occupied b s d x hn hs hw

theorem direct_integer_recover (g k n : Nat) (f : Formula) (i : Incidence)
    (hi : i ∈ (directPrepared g k n f).incidences) (x : Nat → Int) :
    integerDecode (directPrepared g k n f) i
      (integerAdvice (directPrepared g k n f) x) x = x i.edge.2 := by
  obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
  simp [integerDecode,directPrepared,integerAdvice,GIR.Linear.constant,signedFold,lookup,weight]

#print axioms integerHint_linear
#print axioms integerHint_bool
#print axioms integerHint_two_local
#print axioms lookup_linear
#print axioms adviceTerm_linear
#print axioms integerAdvice_bool
#print axioms integer_recover_occupied
#print axioms integerDecode_bool
#print axioms prepare_integer_recover
#print axioms direct_integer_recover

end GIR.Counting
