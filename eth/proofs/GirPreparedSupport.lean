import GirPlacementAdmission
import GirGeographicCount

/-! Occupied-copy locality and marker support of the actual prepared terms. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

private theorem swap_coord (s : Mask) (x y : Address) (a : Nat)
    (hs : a < s.length) (hx : x.length = s.length) (hy : y.length = s.length) :
    (swap s x y).1[a]! = (if s[a]! then y[a]! else x[a]!) ∧
    (swap s x y).2[a]! = (if s[a]! then x[a]! else y[a]!) := by
  induction s generalizing x y a with
  | nil => simp at hs
  | cons b s ih =>
    cases x with
    | nil => simp at hx
    | cons c x =>
      cases y with
      | nil => simp at hy
      | cons e y =>
        cases a with
        | zero => cases b <;> simp [swap]
        | succ a =>
          have h := ih x y a (by simpa using hs) (by simpa using hx) (by simpa using hy)
          cases b <;> simpa [swap] using h

theorem mismatches_length (x y : Address) (h : x.length = y.length) :
    (mismatches x y).length = x.length := by simp [mismatches,h]

theorem mismatches_sum (x y : Address) : (mismatches x y).sum = distance x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [mismatches,List.zipWith_cons_cons,List.sum_cons,distance]
      rw [show (List.zipWith (fun a b : Nat => if a == b then 0 else 1) x y).sum =
        distance x y from ih y]
      by_cases h : a = b <;> simp [h]

private theorem copy_member (p : Placement) (c : List Slot) (hc : c ∈ copies p)
    (s t : Slot) (hs : s ∈ c) (ht : t ∈ c) :
    s ∈ p.slots ∧ t ∈ p.slots ∧ s.labels = t.labels := by
  unfold copies at hc
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp hc
  have h1 := List.mem_filter.mp hs
  have h2 := List.mem_filter.mp ht
  exact ⟨h1.1,h2.1,congrArg Prod.snd ((beq_iff_eq.mp h1.2).trans (beq_iff_eq.mp h2.2).symm)⟩

private theorem slot_facts (g k n : Nat) (rows : List (List Nat)) (hg : 2 ≤ g) (_hk : 0 < k)
    (hv : validGraph n rows = true) (s : Slot) (hs : s ∈ (place g k n rows).slots) :
    s.mask.length = 2*k ∧ weight s.mask = k ∧
    swap s.mask s.labels.1 s.labels.2 =
      pairOf (place g k n rows).variables (place g k n rows).predicates s.edge ∧
    s.labels.1.length = 2*k ∧ s.labels.2.length = 2*k := by
  have h := place_mask_mem g k n rows s hs
  have hm := (mem_addresses _ _).mp h
  rw [place_slots] at hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  have he : z.1 ∈ edges rows := by
    have hh := List.mem_zipIdx (show (z.1,z.2) ∈ (edges rows).zipIdx from hz)
    simp only [Nat.zero_add,Nat.sub_zero] at hh
    rw [hh.2.2]; exact List.getElem_mem hh.2.1
  have hv' := pair_valid g (2*k) n rows (by omega) hv z.1 he
  refine ⟨hm.1,hm.2,alloc_compatible _ _ _ _ _ hv'.1.1 hv'.2.1,?_,?_⟩
  all_goals
    unfold allocSlot
    dsimp only
    have hw := unrank_length (2*k) k (((edges rows).take z.2).countP
      (fun f => pairOf ((List.range n).map (vertexColor g (2*k))) (predColors g (2*k) rows) f ==
        pairOf ((List.range n).map (vertexColor g (2*k)))
          (predColors g (2*k) rows) z.1) % databaseSizeRun k)
    have hs := swap_valid _ _ _ g (hv'.1.1.trans hw.symm) (hv'.2.1.trans hw.symm) hv'.1.2 hv'.2.2
    first | exact hs.1.1.trans hw | exact hs.2.1.trans hw

/-- The two possible colors of any occupied slot in a copy on one axis. -/
theorem occupied_slot_two_colors (g k n : Nat) (rows : List (List Nat))
    (hg : 2 ≤ g) (hk : 0 < k) (hv : validGraph n rows = true)
    (c : List Slot) (hc : c ∈ copies (place g k n rows)) (s t : Slot)
    (hs : s ∈ c) (ht : t ∈ c) (a : Nat) (ha : a < 2*k) :
    (place g k n rows).variables[t.edge.2]![a]! = (place g k n rows).predicates[s.edge.1]![a]! ∨
    (place g k n rows).variables[t.edge.2]![a]! = (place g k n rows).variables[s.edge.2]![a]! := by
  have h := copy_member _ _ hc s t hs ht
  have hs' := slot_facts g k n rows hg hk hv s h.1
  have ht' := slot_facts g k n rows hg hk hv t h.2.1
  have hsc := swap_coord s.mask s.labels.1 s.labels.2 a (by omega) (by omega) (by omega)
  have htc := swap_coord t.mask t.labels.1 t.labels.2 a (by omega) (by omega) (by omega)
  rw [hs'.2.2.1] at hsc
  rw [ht'.2.2.1] at htc
  rw [h.2.2] at hsc
  simp only [pairOf] at hsc htc
  cases hsb : s.mask[a]! <;> cases htb : t.mask[a]! <;> simp_all

/-- A nonzero occupied-copy coefficient obeys the quantitative geography bound. -/
theorem occupied_coefficient_distance {p q : Nat} (par : Parameters p q)
    (g n : Nat) (rows : List (List Nat)) (hg : 2 ≤ g) (hk : 0 < par.k)
    (hv : validGraph n rows = true) (c : List Slot) (hc : c ∈ copies (place g par.k n rows))
    (s t : Slot) (hs : s ∈ c) (ht : t ∈ c) (hn : GIR.Linear.coefficient s.mask t.mask par.d ≠ 0) :
    q*distance (place g par.k n rows).predicates[s.edge.1]!
      (place g par.k n rows).variables[t.edge.2]! ≤ p*(2*par.k) := by
  have h := copy_member _ _ hc s t hs ht
  have hs' := slot_facts g par.k n rows hg hk hv s h.1
  have ht' := slot_facts g par.k n rows hg hk hv t h.2.1
  have hfar : par.d < miss s.mask t.mask := by
    by_cases hbad : par.d < miss s.mask t.mask
    · exact hbad
    · exact False.elim (hn (GIR.Linear.coefficient_zero_near _ _ _ (by omega)))
  have hh := compatible_far par s.mask t.mask s.labels.1 s.labels.2
    (mem_addresses _ _ |>.mpr ⟨hs'.1,hs'.2.1⟩) (mem_addresses _ _ |>.mpr ⟨ht'.1,ht'.2.1⟩)
    (by omega) (by omega) hfar
  rw [hs'.2.2.1] at hh
  rw [h.2.2,ht'.2.2.1] at hh
  exact hh

/-- Each actual prepared incidence and each retained term originate from the
same occupied copy, with the exact nonzero coefficient and marker. -/
theorem prepared_term_origin (p : Placement) (d : Nat) (f : Formula)
    (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (v : LinearTerm) (hv : v ∈ i.terms) :
    ∃ c ∈ copies p, ∃ s ∈ c, ∃ t ∈ c,
      i.edge = s.edge ∧ i.mask = s.mask ∧ v.varId = t.edge.2 ∧
      v.coefficient = GIR.Linear.coefficient s.mask t.mask d ∧ v.coefficient ≠ 0 ∧
      v.degree = mismatches p.predicates[s.edge.1]! p.variables[t.edge.2]! := by
  unfold prepare at hi
  obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
  obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hv
  dsimp only at he
  split at he
  · contradiction
  · rename_i hne
    cases he
    have hzc := List.mem_zipIdx (show (z.1,z.2) ∈ (copies p).zipIdx from hz)
    simp only [Nat.zero_add,Nat.sub_zero] at hzc
    have hc : z.1 ∈ copies p := by rw [hzc.2.2]; exact List.getElem_mem hzc.2.1
    exact ⟨z.1,hc,s,hs,t,ht,rfl,rfl,rfl,rfl,(fun h => hne (beq_iff_eq.mpr h)),rfl⟩

theorem prepared_term_support {a b : Nat} (par : Parameters a b)
    (g n : Nat) (f : Formula) (hg : 2 ≤ g) (hk : 0 < par.k)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (i : Incidence)
    (hi : i ∈ (prepare (place g par.k n (f.map (List.map Prod.fst))) par.d f).incidences)
    (v : LinearTerm) (ht : v ∈ i.terms) :
    let p := place g par.k n (f.map (List.map Prod.fst))
    v.degree.length = 2*par.k ∧ b*v.degree.sum ≤ a*(2*par.k) ∧
    ∀ j < 2*par.k, p.variables[v.varId]![j]! = p.predicates[i.edge.1]![j]! ∨
      p.variables[v.varId]![j]! = p.variables[i.edge.2]![j]! := by
  let rows := f.map (List.map Prod.fst)
  let p := place g par.k n rows
  obtain ⟨c,hc,s,hs,t,ht',he,_,hvar,hcoeff,hn,hdeg⟩ := prepared_term_origin p par.d f i hi v ht
  have h := copy_member p c hc s t hs ht'
  have hse : s.edge ∈ edges rows := by
    rw [← place_edges g par.k n rows]; exact List.mem_map.mpr ⟨s,h.1,rfl⟩
  have hte : t.edge ∈ edges rows := by
    rw [← place_edges g par.k n rows]; exact List.mem_map.mpr ⟨t,h.2.1,rfl⟩
  have hsp := pair_valid g (2*par.k) n rows (by omega) hv s.edge hse
  have htp := pair_valid g (2*par.k) n rows (by omega) hv t.edge hte
  dsimp only
  rw [hdeg, mismatches_sum]
  refine ⟨?_,occupied_coefficient_distance par g n rows hg hk hv c hc s t hs ht' (hcoeff ▸ hn),?_⟩
  · exact (mismatches_length _ _ (hsp.2.1.trans htp.1.1.symm)).trans hsp.2.1
  · intro j hj
    rw [he,hvar]
    exact occupied_slot_two_colors g par.k n rows hg hk hv c hc s t hs ht' j hj

private theorem sum_cap (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ c*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem sum_ones (xs : List α) : (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,Nat.add_comm]

private theorem dedup_nodup [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup_nodup _⟩
    intro h
    have h' := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at h'
termination_by xs.length
decreasing_by have h := List.length_filter_le (fun b => !b == x) xs; simp; omega

theorem copies_total_length (p : Placement) :
    ((copies p).map List.length).sum = p.slots.length := by
  have h := weighted_partition p.slots (p.slots.map copyKey).eraseDups copyKey (fun _ => 1)
    (dedup_nodup _) (fun s hs => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩))
  simpa [copies,List.map_map,Function.comp_def,List.countP_eq_length_filter,sum_ones] using h

theorem prepared_length (p : Placement) (d : Nat) (f : Formula) :
    (prepare p d f).incidences.length = p.slots.length := by
  unfold prepare
  rw [List.length_flatMap]
  simp only [List.length_map]
  have h : ((copies p).zipIdx.map (fun z => z.1.length)) = (copies p).map List.length := by
    have aux (cs : List (List Slot)) (j : Nat) :
        (cs.zipIdx j).map (fun z => z.1.length) = cs.map List.length := by
      induction cs generalizing j with
      | nil => rfl
      | cons c cs ih => simp [List.zipIdx_cons,ih]
    exact aux _ _
  rw [h,copies_total_length]

theorem edges_bound (n : Nat) (rows : List (List Nat)) (hv : validGraph n rows = true) :
    (edges rows).length ≤ 3*n := by
  have h := weighted_partition (edges rows) (List.range n) Prod.snd (fun _ => 1) List.nodup_range
    (fun e he => List.mem_range.mpr (edge_indices n rows hv e he).2)
  have he : ((List.range n).map fun j =>
      (edges rows).countP (fun e => e.2 == j)).sum = (edges rows).length := by
    simpa [sum_ones] using h
  rw [← he]
  have hdeg := (Bool.and_eq_true_iff.mp hv).2
  have hb := sum_cap (List.range n) (fun j => (edges rows).countP (fun e => e.2 == j)) 3
    (fun j hj => of_decide_eq_true (List.all_eq_true.mp hdeg j hj))
  simpa using hb

private theorem max_cap (xs : List Nat) (a c : Nat) (ha : a ≤ c)
    (h : ∀ x ∈ xs, x ≤ c) : xs.foldl max a ≤ c := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max a x) (Nat.max_le_of_le_of_le ha (h x (by simp))) (fun y hy => h y (by simp [hy]))

/-- The actual prepared support gate, with an explicit sufficient marker cap. -/
theorem support_admitted {a b : Nat} (par : Parameters a b) (g n cap : Nat) (f : Formula)
    (hg : 2 ≤ g) (hk : 0 < par.k) (hb : 0 < b)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (hcap : 3*n*(a*(2*par.k)/b) ≤ (2*par.k)*cap) :
    supportOK (prepare (place g par.k n (f.map (List.map Prod.fst))) par.d f) cap = true := by
  let rows := f.map (List.map Prod.fst)
  let p := place g par.k n rows
  let prep := prepare p par.d f
  unfold supportOK
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro t ht
    have h := prepared_term_support par g n f hg hk hv i hi t ht
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1,
      List.all_eq_true.mpr (fun j hj => by
        change (p.variables[t.varId]![j]! == p.predicates[i.edge.1]![j]! ||
          p.variables[t.varId]![j]! == p.variables[i.edge.2]![j]!) = true
        exact Bool.or_eq_true_iff.mpr
          ((h.2.2 j (List.mem_range.mp hj)).imp beq_iff_eq.mpr beq_iff_eq.mpr))⟩
  · apply decide_eq_true
    change (prep.incidences.map (fun i => (i.terms.map (fun t => t.degree.sum)).foldl max 0)).sum ≤
      (2*par.k)*cap
    have hmax : ∀ i ∈ prep.incidences,
        (i.terms.map (fun t => t.degree.sum)).foldl max 0 ≤ a*(2*par.k)/b := by
      intro i hi
      apply max_cap _ _ _ (Nat.zero_le _)
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      have h := (prepared_term_support par g n f hg hk hv i hi t ht).2.1
      exact (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using h)
    have hlen : prep.incidences.length ≤ 3*n := by
      change (prepare p par.d f).incidences.length ≤ 3*n
      rw [prepared_length]
      have he := congrArg List.length (place_edges g par.k n rows)
      simp only [List.length_map] at he
      rw [he]
      exact edges_bound n rows hv
    calc
      _ ≤ (a*(2*par.k)/b)*prep.incidences.length := sum_cap _ _ _ hmax
      _ ≤ (a*(2*par.k)/b)*(3*n) := Nat.mul_le_mul_left _ hlen
      _ ≤ _ := by rw [Nat.mul_comm]; exact hcap

/-- The scheduled cap has ample rounding slack because the local RIR
    tolerance is a/(4*b). The extra hypothesis is a finite small-size gate. -/
theorem scheduled_support (a b g n : Nat) (f : Formula) (hp : 0 < a)
    (hq : 2*a < b) (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (hn : b ≤ 3*a*n) :
    supportOK (prepare (place g (universalK (4*b)) n (f.map (List.map Prod.fst)))
      (universalD a (4*b)) f) (3*a*n/b) = true := by
  let par := parametersRun a (4*b) hp (by omega)
  have hb : 0 < b := by omega
  have hk : 0 < par.k := by
    change 0 < universalK (4*b)
    unfold universalK
    apply Nat.mul_pos (by omega)
    apply Nat.mul_pos (by decide)
    apply Nat.mul_pos (by omega)
    apply Nat.mul_pos (by decide)
    omega
  change supportOK (prepare (place g par.k n (f.map (List.map Prod.fst))) par.d f) (3*a*n/b) = true
  apply support_admitted par g n _ f hg hk (by omega) hv
  let u := 2*par.k
  let t := 3*a*n/b
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hn)
  have hrem := Nat.mod_add_div (3*a*n) b
  have hmod := Nat.mod_lt (3*a*n) hb
  have ht' : b ≤ b*t := by simpa using Nat.mul_le_mul_left b ht
  have hrate : 3*a*n ≤ (4*b)*t := by
    change 3*a*n%b+b*t = 3*a*n at hrem
    change 3*a*n ≤ (4*b)*t
    have he : (4*b)*t = 4*(b*t) := Nat.mul_assoc _ _ _
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*b by omega)
  calc
    (4*b)*(3*n*(a*u/(4*b))) = 3*n*((4*b)*(a*u/(4*b))) := by ac_rfl
    _ ≤ 3*n*(a*u) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = u*(3*a*n) := by ac_rfl
    _ ≤ u*((4*b)*t) := Nat.mul_le_mul_left _ hrate
    _ = (4*b)*(u*t) := by ac_rfl

theorem threshold_covers_rounding (a b g n : Nat) (ha : 0 < a) (hb : 0 < b)
    (hg : 2 ≤ g) (hn : paddingThreshold g (universalK (4*b)) ≤ n) : b ≤ 3*a*n := by
  let k := universalK (4*b)
  have hk : b ≤ k := by
    change b ≤ universalK (4*b)
    unfold universalK
    apply Nat.le_trans (show b ≤ 4*b by omega)
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide)
      (Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (by omega))))
  have hp : k ≤ g^(2*k) := by
    have h1 : k ≤ 2^(2*k) := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hg _)
  have hC : g^(2*k) ≤ n := by
    unfold paddingThreshold at hn
    change 3*g^(2*k)+3*(g^(2*k))^2*(1+g^(2*k)+(g^(2*k))^2+(g^(2*k))^3)+
      (g^(2*k))^2*databaseSizeRun k ≤ n at hn
    omega
  have h3 : 1 ≤ 3*a := by omega
  exact Nat.le_trans (Nat.le_trans hk (Nat.le_trans hp hC))
    (by simpa using Nat.mul_le_mul_right n h3)

/-- All four actual admission gates in admittedRun pass above the same
    graph-independent threshold. No change to the counting runtime. -/
theorem universal_prepared_admission (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (hn : paddingThreshold g (universalK (4*b)) ≤ n) :
    let k := universalK (4*b)
    let d := universalD a (4*b)
    let rows := f.map (List.map Prod.fst)
    let p := place g k n rows
    placementOK n rows p = true ∧ balanceOK n rows p = true ∧
      globalBudgetOK n d a b p = true ∧ supportOK (prepare p d f) (3*a*n/b) = true := by
  have h := universal_geographic_admission a b g n (f.map (List.map Prod.fst)) ha hab hg hv hn
  exact ⟨h.1,h.2.1,h.2.2,scheduled_support a b g n f ha hab hg hv
    (threshold_covers_rounding a b g n ha (by omega) hg hn)⟩

#print axioms occupied_slot_two_colors
#print axioms occupied_coefficient_distance
#print axioms prepared_term_origin
#print axioms prepared_term_support
#print axioms copies_total_length
#print axioms prepared_length
#print axioms edges_bound
#print axioms support_admitted
#print axioms scheduled_support
#print axioms threshold_covers_rounding
#print axioms universal_prepared_admission
/-- The actual left/right hint selectors agree with the copy's labels. -/
theorem occupied_side_coordinates (g k n : Nat) (rows : List (List Nat))
    (hg : 2 ≤ g) (hk : 0 < k) (hv : validGraph n rows = true)
    (c : List Slot) (hc : c ∈ copies (place g k n rows)) (s t : Slot)
    (hs : s ∈ c) (ht : t ∈ c) (a : Nat) (ha : a < 2*k) :
    (place g k n rows).variables[t.edge.2]![a]! =
      (if t.mask[a]! then s.labels.2[a]! else s.labels.1[a]!) ∧
    (place g k n rows).predicates[t.edge.1]![a]! =
      (if t.mask[a]! then s.labels.1[a]! else s.labels.2[a]!) := by
  have h := copy_member _ _ hc s t hs ht
  have ht' := slot_facts g k n rows hg hk hv t h.2.1
  have htc := swap_coord t.mask t.labels.1 t.labels.2 a (by omega) (by omega) (by omega)
  rw [ht'.2.2.1,← h.2.2] at htc
  exact htc

#print axioms occupied_side_coordinates

end GIR.Counting
