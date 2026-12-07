import GirIncidenceBalance

/-! Collision freedom and admission of the existing cyclic allocator. -/
namespace GIR.Embedding
open GIR.RobustRetrieval

theorem prefix_count_mono (xs : List α) (p : α → Bool) (i j : Nat) (h : i ≤ j) :
    (xs.take i).countP p ≤ (xs.take j).countP p := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i ≤ j
    · rw [List.take_add_one,List.countP_append]
      exact Nat.le_trans (ih hi) (Nat.le_add_right _ _)
    · have he : i = j+1 := by omega
      subst i
      exact Nat.le_refl _

theorem prefix_rank_lt (xs : List α) (p : α → Bool) (i j : Nat)
    (hi : i < xs.length) (hij : i < j) (hp : p xs[i] = true) :
    (xs.take i).countP p < (xs.take j).countP p := by
  have hm := prefix_count_mono xs p (i+1) j (by omega)
  rw [List.take_succ_eq_append_getElem hi,List.countP_append] at hm
  simp [hp] at hm
  omega

def allocSlot (xs ps : List Address) (es : List Edge) (k : Nat) (z : Edge × Nat) : Slot :=
  let (x,y) := pairOf xs ps z.1
  let rank := (es.take z.2).countP (fun f => pairOf xs ps f == (x,y))
  let L := databaseSizeRun k
  let s := unrank (2*k) k (rank%L)
  ⟨z.1,rank/L,swap s x y,s⟩

theorem place_slots (g k n : Nat) (rows : List (List Nat)) :
    (place g k n rows).slots = (edges rows).zipIdx.map
      (allocSlot ((List.range n).map (vertexColor g (2*k))) (predColors g (2*k) rows)
        (edges rows) k) := rfl

theorem alloc_mask_length (xs ps : List Address) (es : List Edge) (k : Nat) (z : Edge × Nat) :
    (allocSlot xs ps es k z).mask.length = 2*k := by
  simp [allocSlot,unrank_length]

theorem alloc_mask_weight (xs ps : List Address) (es : List Edge) (k : Nat) (z : Edge × Nat) :
    weight (allocSlot xs ps es k z).mask = k := by
  unfold allocSlot
  dsimp only
  apply unrank_weight
  rw [← addresses_length, ← databaseSizeRun_eq]
  apply Nat.mod_lt
  rw [databaseSizeRun_eq,addresses_length]
  exact binom_pos _ _ (by omega)

theorem alloc_compatible (xs ps : List Address) (es : List Edge) (k : Nat) (z : Edge × Nat)
    (hx : (pairOf xs ps z.1).1.length = 2*k)
    (hy : (pairOf xs ps z.1).2.length = 2*k) :
    swap (allocSlot xs ps es k z).mask (allocSlot xs ps es k z).labels.1
      (allocSlot xs ps es k z).labels.2 = pairOf xs ps z.1 := by
  unfold allocSlot
  dsimp only
  apply swap_involution <;> rw [unrank_length] <;> first | exact hx.symm | exact hy.symm

theorem alloc_collision (xs ps : List Address) (es : List Edge) (k : Nat)
    (i j : Nat) (hi : i < es.length) (hj : j < es.length) (hij : i < j)
    (hx : ∀ e ∈ es, (pairOf xs ps e).1.length = 2*k)
    (hy : ∀ e ∈ es, (pairOf xs ps e).2.length = 2*k)
    (hc : copyKey (allocSlot xs ps es k (es[i],i)) = copyKey (allocSlot xs ps es k (es[j],j))) :
    (allocSlot xs ps es k (es[i],i)).mask ≠ (allocSlot xs ps es k (es[j],j)).mask := by
  intro hm
  have hl := congrArg Prod.snd hc
  have hb := congrArg Prod.fst hc
  have hci := alloc_compatible xs ps es k (es[i],i)
    (hx _ (List.getElem_mem hi)) (hy _ (List.getElem_mem hi))
  have hcj := alloc_compatible xs ps es k (es[j],j)
    (hx _ (List.getElem_mem hj)) (hy _ (List.getElem_mem hj))
  change (allocSlot xs ps es k (es[i],i)).labels = (allocSlot xs ps es k (es[j],j)).labels at hl
  rw [hm,hl,hcj] at hci
  let p := fun e => pairOf xs ps e == pairOf xs ps es[i]
  have hr := prefix_rank_lt es p i j hi hij (by simp [p])
  let ri := (es.take i).countP p
  let rj := (es.take j).countP p
  let L := databaseSizeRun k
  have hL : L = binom (2*k) k := by simp [L,databaseSizeRun_eq,addresses_length]
  have hpos : 0 < L := by rw [hL]; exact binom_pos _ _ (by omega)
  change ri / L = (es.take j).countP (fun f => pairOf xs ps f == pairOf xs ps es[j]) / L at hb
  rw [hci] at hb
  change ri/L = rj/L at hb
  change unrank (2*k) k (ri%L) = unrank (2*k) k
    (((es.take j).countP (fun f => pairOf xs ps f == pairOf xs ps es[j]))%L) at hm
  rw [hci] at hm
  change unrank (2*k) k (ri%L) = unrank (2*k) k (rj%L) at hm
  have he := unrank_injective (2*k) k (ri%L) (rj%L)
    (hL ▸ Nat.mod_lt _ hpos) (hL ▸ Nat.mod_lt _ hpos) hm
  have hr' : ri = rj := Nat.ext_div_mod hb he
  exact (Nat.ne_of_lt hr) hr'


theorem vertexColor_valid (g u j : Nat) (hg : 0 < g) :
    (vertexColor g u j).length = u ∧ ∀ a ∈ vertexColor g u j, a < g :=
  ⟨digits_length _ _ _, digits_bounded _ _ _ hg⟩

theorem colors_valid (g u n : Nat) (rows : List (List Nat)) (hg : 0 < g) :
    ∀ a ∈ (List.range n).map (vertexColor g u) ++ predColors g u rows,
      a.length = u ∧ ∀ c ∈ a, c < g := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact vertexColor_valid _ _ _ hg
  · unfold predColors at ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact vertexColor_valid _ _ _ hg

theorem edge_indices (n : Nat) (rows : List (List Nat)) (hv : validGraph n rows = true)
    (e : Edge) (he : e ∈ edges rows) : e.1 < rows.length ∧ e.2 < n := by
  obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  have h := List.mem_zipIdx (show (z.1,z.2) ∈ rows.zipIdx from hz)
  simp only [Nat.zero_add,Nat.sub_zero] at h
  have hr : z.1 ∈ rows := by rw [h.2.2]; exact List.getElem_mem h.2.1
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).1 z.1 hr
  simp at ha
  exact ⟨h.2.1,ha.2 j hj⟩

theorem pair_valid (g u n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) (e : Edge) (he : e ∈ edges rows) :
    let p := pairOf ((List.range n).map (vertexColor g u)) (predColors g u rows) e
    (p.1.length = u ∧ ∀ c ∈ p.1, c < g) ∧ (p.2.length = u ∧ ∀ c ∈ p.2, c < g) := by
  have hi := edge_indices n rows hv e he
  let xs := (List.range n).map (vertexColor g u)
  let ps := predColors g u rows
  have hxs : e.2 < xs.length := by simpa [xs] using hi.2
  have hps : e.1 < ps.length := by simpa [ps,predColors] using hi.1
  have hx : xs[e.2]! ∈ xs := by rw [getElem!_pos xs e.2 hxs]; exact List.getElem_mem hxs
  have hp : ps[e.1]! ∈ ps := by rw [getElem!_pos ps e.1 hps]; exact List.getElem_mem hps
  exact ⟨colors_valid g u n rows hg _ (List.mem_append_left _ hx),
    colors_valid g u n rows hg _ (List.mem_append_right _ hp)⟩

theorem copy_masks_nodup (xs ps : List Address) (es : List Edge) (k : Nat)
    (hx : ∀ e ∈ es, (pairOf xs ps e).1.length = 2*k)
    (hy : ∀ e ∈ es, (pairOf xs ps e).2.length = 2*k) (key : Nat × Pair) :
    (((es.zipIdx.map (allocSlot xs ps es k)).filter
      (fun s => copyKey s == key)).map Slot.mask).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_filter,List.pairwise_map,
    List.pairwise_iff_getElem]
  intro i j hi hj hij hki hkj
  simp only [List.getElem_zipIdx] at hki hkj ⊢
  simp only [Nat.zero_add] at hki hkj ⊢
  exact alloc_collision xs ps es k i j (by simpa using hi) (by simpa using hj) hij hx hy
    ((beq_iff_eq.mp hki).trans (beq_iff_eq.mp hkj).symm)

theorem place_collision_free (g k n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) :
    ∀ c ∈ copies (place g k n rows), (c.map Slot.mask).Nodup := by
  intro c hc
  unfold copies at hc
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp hc
  rw [place_slots]
  apply copy_masks_nodup
  · intro e he; exact (pair_valid g (2*k) n rows hg hv e he).1.1
  · intro e he; exact (pair_valid g (2*k) n rows hg hv e he).2.1

theorem place_admitted (g k n : Nat) (rows : List (List Nat)) (hg : 2 ≤ g) (hk : 0 < k)
    (hv : validGraph n rows = true) : placementOK n rows (place g k n rows) = true := by
  unfold placementOK
  have hp : (place g k n rows).g = g := rfl
  have hpk : (place g k n rows).k = k := rfl
  rw [hp,hpk]
  have h1 : (place g k n rows).variables.length = n := by simp [place]
  have h2 : (place g k n rows).predicates.length = rows.length := by simp [place,predColors]
  rw [h1,h2,place_edges]
  have h0 : decide (2 ≤ g ∧ 0 < k ∧ n = n ∧ rows.length = rows.length ∧
      edges rows = edges rows) = true :=
    decide_eq_true ⟨hg,hk,rfl,rfl,rfl⟩
  rw [h0]
  simp only [Bool.true_and,Bool.and_eq_true_iff]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,place_cluster_bound g k n rows (by omega)⟩
  · apply List.all_eq_true.mpr
    intro a ha
    have h := colors_valid g (2*k) n rows (by omega) a ha
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1,
      List.all_eq_true.mpr (fun c hc => decide_eq_true (h.2 c hc))⟩
  · apply List.all_eq_true.mpr
    intro s hs
    rw [place_slots] at hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    have he : z.1 ∈ edges rows := by
      have hh := List.mem_zipIdx (show (z.1,z.2) ∈ (edges rows).zipIdx from hz)
      simp only [Nat.zero_add,Nat.sub_zero] at hh
      rw [hh.2.2]; exact List.getElem_mem hh.2.1
    have h := pair_valid g (2*k) n rows (by omega) hv z.1 he
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (alloc_mask_length _ _ _ _ _),beq_iff_eq.mpr (alloc_mask_weight _ _ _ _ _)⟩,
      beq_iff_eq.mpr (alloc_compatible _ _ _ _ _ h.1.1 h.2.1)⟩
  · apply List.all_eq_true.mpr
    intro c hc
    exact decide_eq_true (place_collision_free g k n rows (by omega) hv c hc)


theorem place_mask_mem (g k n : Nat) (rows : List (List Nat)) (s : Slot)
    (hs : s ∈ (place g k n rows).slots) : s.mask ∈ addresses k := by
  rw [place_slots] at hs
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
  exact (mem_addresses _ _).mpr ⟨alloc_mask_length _ _ _ _ _,alloc_mask_weight _ _ _ _ _⟩

/-- Every occupied copy fits in the exact RIR database capacity. -/
theorem place_copy_capacity (g k n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) (c : List Slot) (hc : c ∈ copies (place g k n rows)) :
    c.length ≤ databaseSizeRun k := by
  have hn := place_collision_free g k n rows hg hv c hc
  have hsub : c.map Slot.mask ⊆ addresses k := by
    intro m hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    have hc' := hc
    unfold copies at hc'
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hc'
    exact place_mask_mem g k n rows s (List.mem_filter.mp hs).1
  have h := hn.length_le_of_subset hsub
  simpa [databaseSizeRun_eq] using h

private theorem dedup_keys [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup_keys _⟩
    intro h
    have h' := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at h'
termination_by xs.length
decreasing_by have h := List.length_filter_le (fun b => !b == x) xs; simp; omega


private theorem flatMap_length_const (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy])),Nat.add_comm]

/-- Proof-only finite universe of geographic labels. The allocator does not enumerate it. -/
def addressUniverse (g : Nat) : Nat → List Address
  | 0 => [[]]
  | u+1 => (List.range g).flatMap fun c => (addressUniverse g u).map (c::·)

theorem addressUniverse_length (g u : Nat) : (addressUniverse g u).length = g^u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [addressUniverse,flatMap_length_const _ _ (g^u) (by intro c hc; simp [ih]),
      List.length_range,Nat.pow_succ,Nat.mul_comm]

theorem addressUniverse_complete (g u : Nat) (a : Address)
    (hl : a.length = u) (hb : ∀ c ∈ a, c < g) : a ∈ addressUniverse g u := by
  induction u generalizing a with
  | zero => have h : a = [] := List.length_eq_zero_iff.mp hl; subst a; simp [addressUniverse]
  | succ u ih =>
    cases a with
    | nil => simp at hl
    | cons c a =>
      apply List.mem_flatMap.mpr
      exact ⟨c,List.mem_range.mpr (hb c (by simp)),List.mem_map.mpr
        ⟨a,ih a (by simpa using hl) (fun x hx => hb x (by simp [hx])),rfl⟩⟩

theorem swap_valid (s : Mask) (x y : Address) (g : Nat)
    (hx : x.length = s.length) (hy : y.length = s.length)
    (hxb : ∀ c ∈ x, c < g) (hyb : ∀ c ∈ y, c < g) :
    ((swap s x y).1.length = s.length ∧ ∀ c ∈ (swap s x y).1, c < g) ∧
    ((swap s x y).2.length = s.length ∧ ∀ c ∈ (swap s x y).2, c < g) := by
  induction s generalizing x y with
  | nil => cases x <;> cases y <;> simp_all [swap]
  | cons b s ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        have h := ih x y (by simpa using hx) (by simpa using hy)
          (fun z hz => hxb z (by simp [hz])) (fun z hz => hyb z (by simp [hz]))
        have ha := hxb a (by simp)
        have hc := hyb c (by simp)
        cases b <;> simp [swap,h.1.1,h.2.1,ha,hc] <;> exact ⟨h.1.2,h.2.2⟩

/-- The actual maximum-count receipt is at least each occurring count. -/
theorem fold_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih _)

theorem fold_max_mem (xs : List Nat) (a x : Nat) (hx : x ∈ xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right a x) (fold_max_ge ys _)
    · exact ih _ hx

theorem rank_lt_peak (xs ps : List Address) (es : List Edge) (i : Nat) (hi : i < es.length) :
    let pairs := es.map (pairOf xs ps)
    let peak := (pairs.eraseDups.map (fun a => pairs.countP (· == a))).foldl max 0
    (es.take i).countP (fun e => pairOf xs ps e == pairOf xs ps es[i]) < peak := by
  let p := fun e => pairOf xs ps e == pairOf xs ps es[i]
  have hr := prefix_rank_lt es p i es.length hi hi (by simp [p])
  rw [List.take_length] at hr
  apply Nat.lt_of_lt_of_le hr
  apply fold_max_mem
  apply List.mem_map.mpr
  refine ⟨pairOf xs ps es[i],
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩),?_⟩
  rw [List.countP_map]
  rfl

theorem block_lt_ceil (r peak L : Nat) (hr : r < peak) (hL : 0 < L) :
    r/L < (peak+L-1)/L := by
  apply (Nat.div_lt_iff_lt_mul hL).mpr
  have h := Nat.div_add_mod (peak+L-1) L
  have hm := Nat.mod_lt (peak+L-1) hL
  rw [Nat.mul_comm]
  omega

/-- Proof-only universe for keys, including unused copies. -/
def copyUniverse (g u blocks : Nat) : List (Nat × Pair) :=
  (List.range blocks).flatMap fun b =>
    (addressUniverse g u).flatMap fun x => (addressUniverse g u).map fun y => (b,(x,y))

theorem copyUniverse_length (g u blocks : Nat) :
    (copyUniverse g u blocks).length = blocks*(g^u)^2 := by
  unfold copyUniverse
  rw [flatMap_length_const _ _ ((g^u)^2),List.length_range]
  intro b hb
  rw [flatMap_length_const _ _ (g^u) (by intro x hx; simp [addressUniverse_length]),
    addressUniverse_length,Nat.pow_succ,Nat.pow_one]

theorem copyUniverse_mem (g u blocks b : Nat) (x y : Address) (hb : b < blocks)
    (hx : x ∈ addressUniverse g u) (hy : y ∈ addressUniverse g u) :
    (b,(x,y)) ∈ copyUniverse g u blocks :=
  List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,List.mem_flatMap.mpr
    ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩

/-- Exact second quantitative conjunct of balanceOK, bounding occupied copies. -/
theorem place_copies_bound (g k n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) :
    let p := place g k n rows
    let K := p.g^(2*p.k)
    let pairs := p.slots.map (fun s => pairOf p.variables p.predicates s.edge)
    let peak := (pairs.eraseDups.map (fun a => pairs.countP (· == a))).foldl max 0
    (copies p).length ≤ ((peak+databaseSizeRun p.k-1)/databaseSizeRun p.k)*K^2 := by
  let p := place g k n rows
  let xs := (List.range n).map (vertexColor g (2*k))
  let ps := predColors g (2*k) rows
  let pairs := (edges rows).map (pairOf xs ps)
  let peak := (pairs.eraseDups.map (fun a => pairs.countP (· == a))).foldl max 0
  let L := databaseSizeRun k
  let blocks := (peak+L-1)/L
  have he : p.slots.map (fun s => pairOf p.variables p.predicates s.edge) = pairs := by
    change p.slots.map (pairOf xs ps ∘ Slot.edge) = (edges rows).map (pairOf xs ps)
    rw [← List.map_map]
    change ((place g k n rows).slots.map Slot.edge).map (pairOf xs ps) = _
    rw [place_edges]
  dsimp only
  change (copies p).length ≤ _
  rw [he]
  change (copies p).length ≤ blocks*(g^(2*k))^2
  unfold copies
  rw [List.length_map,← copyUniverse_length g (2*k) blocks]
  apply (dedup_keys _).length_le_of_subset
  intro key hkey
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hkey)
  change s ∈ (place g k n rows).slots at hs
  rw [place_slots] at hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  have hi := List.mem_zipIdx (show (z.1,z.2) ∈ (edges rows).zipIdx from hz)
  simp only [Nat.zero_add,Nat.sub_zero] at hi
  have he' : z.1 ∈ edges rows := by rw [hi.2.2]; exact List.getElem_mem hi.2.1
  have hpair := pair_valid g (2*k) n rows hg hv z.1 he'
  have hL : 0 < L := by
    rw [show L = databaseSizeRun k from rfl,databaseSizeRun_eq,addresses_length]
    exact binom_pos _ _ (by omega)
  let s := allocSlot xs ps (edges rows) k z
  have hblock : s.block < blocks := by
    change ((edges rows).take z.2).countP
      (fun e => pairOf xs ps e == pairOf xs ps z.1) / L < blocks
    apply block_lt_ceil _ _ _ _ hL
    rw [hi.2.2]
    exact rank_lt_peak xs ps (edges rows) z.2 hi.2.1
  have hmask := alloc_mask_length xs ps (edges rows) k z
  have hsvalid := swap_valid s.mask (pairOf xs ps z.1).1 (pairOf xs ps z.1).2 g
    (hpair.1.1.trans hmask.symm) (hpair.2.1.trans hmask.symm) hpair.1.2 hpair.2.2
  change (s.block,(s.labels.1,s.labels.2)) ∈ _
  have hl : s.labels = swap s.mask (pairOf xs ps z.1).1 (pairOf xs ps z.1).2 := rfl
  apply copyUniverse_mem g (2*k) blocks s.block s.labels.1 s.labels.2 hblock
  · rw [hl]; exact addressUniverse_complete _ _ _ (hsvalid.1.1.trans hmask) hsvalid.1.2
  · rw [hl]; exact addressUniverse_complete _ _ _ (hsvalid.2.1.trans hmask) hsvalid.2.2

theorem place_balance_admitted (g k n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) : balanceOK n rows (place g k n rows) = true := by
  unfold balanceOK
  exact decide_eq_true ⟨place_peak_bound g k n rows hg hv,place_copies_bound g k n rows hg hv⟩


/-- Exact padding overhead from the two quantitative allocation receipts. -/
theorem padding_arithmetic (n K T P L R : Nat) (hK : 0 < K)
    (hp : K*P ≤ 3*((n+K-1)/K)+3*K*T)
    (hr : R ≤ ((P+L-1)/L)*K^2) :
    R*L ≤ 3*n + (3*K+3*K^2*T+K^2*L) := by
  have hc : K*((n+K-1)/K) ≤ n+K := by
    have h := Nat.div_mul_le_self (n+K-1) K
    rw [Nat.mul_comm] at h
    omega
  have h1 := Nat.mul_le_mul_left K hp
  have h2 := Nat.mul_le_mul_left 3 hc
  have h3 := Nat.mul_le_mul_right L hr
  have h4 := Nat.mul_le_mul_right (K^2) (Nat.div_mul_le_self (P+L-1) L)
  have he1 : K*(K*P) = K^2*P := by rw [Nat.pow_succ,Nat.pow_one,Nat.mul_assoc]
  have he2 : K*(3*((n+K-1)/K)+3*K*T) =
      3*(K*((n+K-1)/K))+3*K^2*T := by
    rw [Nat.mul_add,Nat.pow_succ,Nat.pow_one]; ac_rfl
  rw [he1,he2] at h1
  have he3 : ((P+L-1)/L*K^2)*L = ((P+L-1)/L*L)*K^2 := by ac_rfl
  rw [he3] at h3
  have h5 := Nat.mul_le_mul_right (K^2) (show P+L-1 ≤ P+L by omega)
  rw [Nat.add_mul,Nat.mul_comm P (K^2),Nat.mul_comm L (K^2)] at h5
  omega

/-- The exact global packet gate passes once padding slack is absorbed. -/
theorem global_budget_of_padding (n d a b : Nat) (p : Placement)
    (_ha : 0 < a) (_hb : 0 < b)
    (hl : compactBudgetOK p.k d a (4*b) = true)
    (hc : (copies p).length*databaseSizeRun p.k ≤ 4*n) :
    globalBudgetOK n d a b p = true := by
  have h := hl
  rw [compactBudgetOK_eq] at h
  have hlocal := (budgetOK_spec _ _ _ _ h).1
  rw [← adviceSizeRun_eq,← databaseSizeRun_eq] at hlocal
  have h1 := Nat.mul_le_mul_left (copies p).length hlocal
  have h2 := Nat.mul_le_mul_left a hc
  have he : (copies p).length*(4*b*adviceSizeRun p.k d) =
      4*(b*((copies p).length*adviceSizeRun p.k d)) := by ac_rfl
  have he' : (copies p).length*(a*databaseSizeRun p.k) =
      a*((copies p).length*databaseSizeRun p.k) := by ac_rfl
  rw [he,he'] at h1
  have ht : 4*(b*((copies p).length*adviceSizeRun p.k d)) ≤ 4*(a*n) := by
    rw [show 4*(a*n) = a*(4*n) by ac_rfl]
    exact Nat.le_trans h1 h2
  have hn := Nat.le_of_mul_le_mul_left ht (by decide : 0 < 4)
  unfold globalBudgetOK
  exact Bool.and_eq_true_iff.mpr ⟨hl,decide_eq_true hn⟩

theorem place_global_budget (g k n d a b : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) (_ha : 0 < a) (_hb : 0 < b)
    (hl : compactBudgetOK k d a (4*b) = true)
    (hslack : let K := g^(2*k)
      let T := (rows.map (predType g (2*k))).eraseDups.length
      3*K+3*K^2*T+K^2*databaseSizeRun k ≤ n) :
    globalBudgetOK n d a b (place g k n rows) = true := by
  apply global_budget_of_padding _ _ _ _ _ _ha _hb hl
  have hp := place_peak_bound g k n rows hg hv
  dsimp only at hp
  have hgval : (place g k n rows).g = g := rfl
  have hkval : (place g k n rows).k = k := rfl
  rw [hgval,hkval] at hp
  have hr := place_copies_bound g k n rows hg hv
  dsimp only at hr
  rw [hgval,hkval] at hr
  have h := padding_arithmetic n (g^(2*k)) _ _ (databaseSizeRun k)
    (copies (place g k n rows)).length (Nat.pow_pos hg) hp hr
  change (copies (place g k n rows)).length*databaseSizeRun k ≤ 4*n
  omega

/-- Proof-only universe of lists of exactly j elements from a finite list. -/
def listUniverse (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | j+1 => A.flatMap fun a => (listUniverse A j).map (a::·)

theorem listUniverse_length (A : List α) (j : Nat) :
    (listUniverse A j).length = A.length^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [listUniverse,flatMap_length_const _ _ (A.length^j) (by intro a ha; simp [ih]),
      Nat.pow_succ,Nat.mul_comm]

theorem listUniverse_complete (A : List α) (j : Nat) (xs : List α)
    (hl : xs.length = j) (hm : ∀ x ∈ xs, x ∈ A) : xs ∈ listUniverse A j := by
  induction j generalizing xs with
  | zero => have h : xs = [] := List.length_eq_zero_iff.mp hl; subst xs; simp [listUniverse]
  | succ j ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      exact List.mem_flatMap.mpr ⟨x,hm x (by simp),List.mem_map.mpr
        ⟨xs,ih _ (by simpa using hl) (fun y hy => hm y (by simp [hy])),rfl⟩⟩

def typeUniverse (g u : Nat) : List (List Address) :=
  let A := addressUniverse g u
  listUniverse A 0 ++ listUniverse A 1 ++ listUniverse A 2 ++ listUniverse A 3

theorem typeUniverse_length (g u : Nat) :
    (typeUniverse g u).length = 1+g^u+(g^u)^2+(g^u)^3 := by
  simp [typeUniverse,listUniverse_length,addressUniverse_length,Nat.add_assoc]

theorem predType_mem_universe (g u : Nat) (row : List Nat) (hg : 0 < g)
    (hr : row.length ≤ 3) : predType g u row ∈ typeUniverse g u := by
  have hp := List.mergeSort_perm (row.map (vertexColor g u)) (fun a b => decide (a ≤ b))
  have hl : (predType g u row).length = row.length := by
    unfold predType
    rw [hp.length_eq,List.length_map]
  have hm : ∀ a ∈ predType g u row, a ∈ addressUniverse g u := by
    intro a ha
    unfold predType at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
    have h := vertexColor_valid g u j hg
    exact addressUniverse_complete _ _ _ h.1 h.2
  have h := listUniverse_complete (addressUniverse g u) row.length _ hl hm
  have he : row.length = 0 ∨ row.length = 1 ∨ row.length = 2 ∨ row.length = 3 := by omega
  unfold typeUniverse
  rcases he with he | he | he | he <;> rw [he] at h <;> simp [List.mem_append,h]

theorem occurring_types_bound (g u n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) :
    (rows.map (predType g u)).eraseDups.length ≤ 1+g^u+(g^u)^2+(g^u)^3 := by
  rw [← typeUniverse_length]
  apply (dedup_keys _).length_le_of_subset
  intro T hT
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hT)
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).1 row hr
  simp at hh
  exact predType_mem_universe g u row hg hh.1.1

/-- Graph-independent sufficient size threshold, for fixed g,k. -/
def paddingThreshold (g k : Nat) : Nat :=
  let K := g^(2*k)
  3*K+3*K^2*(1+K+K^2+K^3)+K^2*databaseSizeRun k

theorem place_global_budget_uniform (g k n d a b : Nat) (rows : List (List Nat))
    (hg : 0 < g) (hv : validGraph n rows = true) (ha : 0 < a) (hb : 0 < b)
    (hl : compactBudgetOK k d a (4*b) = true) (hn : paddingThreshold g k ≤ n) :
    globalBudgetOK n d a b (place g k n rows) = true := by
  apply place_global_budget _ _ _ _ _ _ _ hg hv ha hb hl
  have h := occurring_types_bound g (2*k) n rows hg hv
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left (3*(g^(2*k))^2) h) _) _) hn

/-- With the explicit rational RIR witness, the placement, balance and
    serialized global advice gates all pass above a graph-independent threshold. -/
theorem universal_geographic_admission (a b g n : Nat) (rows : List (List Nat))
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) (hv : validGraph n rows = true)
    (hn : paddingThreshold g (universalK (4*b)) ≤ n) :
    let k := universalK (4*b)
    let d := universalD a (4*b)
    let p := place g k n rows
    placementOK n rows p = true ∧ balanceOK n rows p = true ∧
      globalBudgetOK n d a b p = true := by
  have hk : 0 < universalK (4*b) := by
    unfold universalK
    apply Nat.mul_pos (by omega)
    apply Nat.mul_pos (by decide)
    apply Nat.mul_pos (by omega)
    apply Nat.mul_pos (by decide)
    omega
  exact ⟨place_admitted _ _ _ _ hg hk hv,place_balance_admitted _ _ _ _ (by omega) hv,
    place_global_budget_uniform _ _ _ _ _ _ _ (by omega) hv ha (by omega)
      (universal_budget a (4*b) ha (by omega)) hn⟩

#print axioms listUniverse_length
#print axioms listUniverse_complete
#print axioms typeUniverse_length
#print axioms predType_mem_universe
#print axioms occurring_types_bound
#print axioms place_global_budget_uniform
#print axioms universal_geographic_admission

#print axioms prefix_count_mono
#print axioms prefix_rank_lt
#print axioms place_slots
#print axioms alloc_mask_length
#print axioms alloc_mask_weight
#print axioms alloc_compatible
#print axioms alloc_collision
#print axioms pair_valid
#print axioms place_collision_free
#print axioms place_admitted
#print axioms place_copy_capacity
#print axioms addressUniverse_length
#print axioms addressUniverse_complete
#print axioms swap_valid
#print axioms rank_lt_peak
#print axioms block_lt_ceil
#print axioms place_copies_bound
#print axioms place_balance_admitted
#print axioms padding_arithmetic
#print axioms global_budget_of_padding
#print axioms place_global_budget

example : placementOK 4 [[0,1],[1,2],[2,3],[3,0]]
    (place 2 1 4 [[0,1],[1,2],[2,3],[3,0]]) = true := by
  first
  | exact place_admitted _ _ _ _ (by decide) (by decide) (by decide)
  | exact place_balance_admitted _ _ _ _ (by decide) (by decide)
example : balanceOK 4 [[0,1],[1,2],[2,3],[3,0]]
    (place 2 1 4 [[0,1],[1,2],[2,3],[3,0]]) = true := by
  first
  | exact place_admitted _ _ _ _ (by decide) (by decide) (by decide)
  | exact place_balance_admitted _ _ _ _ (by decide) (by decide)

end GIR.Embedding
