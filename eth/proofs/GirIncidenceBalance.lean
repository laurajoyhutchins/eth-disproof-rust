import GirPlacementBalance

/-! Weighted reader-type loads for the actual cyclic incidence placement. -/
namespace GIR.Embedding

private theorem sum_add (xs : List α) (f h : α → Nat) :
    (xs.map fun x => f x + h x).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_mul (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map fun x => c*f x).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem sum_mono (xs : List α) (f h : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ h x) : (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hle x (by simp)) (ih (fun y hy => hle y (by simp [hy])))

private theorem sum_zero (xs : List α) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_single [BEq α] [LawfulBEq α] (keys : List α) (a : α) (f : α → Nat)
    (hn : keys.Nodup) (hm : a ∈ keys) :
    (keys.map fun t => if a == t then f t else 0).sum = f a := by
  induction keys with
  | nil => simp at hm
  | cons t ts ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases h : a = t
    · subst t
      have hz : (ts.map fun t => if a == t then f t else 0) = ts.map (fun _ => 0) := by
        apply List.map_congr_left
        intro t ht
        have hne : a ≠ t := fun he => hn'.1 (he ▸ ht)
        simp [hne]
      simp [hz,sum_zero]
    · have hm' : a ∈ ts := by simpa [h] using hm
      simp [h,ih hn'.2 hm']

/-- Weighted partition by a finite list of distinct keys. -/
theorem weighted_partition [BEq β] [LawfulBEq β] (xs : List α) (keys : List β)
    (key : α → β) (w : β → Nat) (hn : keys.Nodup)
    (hc : ∀ x ∈ xs, key x ∈ keys) :
    (keys.map fun t => w t * xs.countP (fun x => key x == t)).sum =
      (xs.map fun x => w (key x)).sum := by
  induction xs with
  | nil => simp [sum_zero]
  | cons x xs ih =>
    have he : (keys.map fun t => w t * (x::xs).countP (fun y => key y == t)) =
        keys.map (fun t => w t * xs.countP (fun y => key y == t) +
          (if key x == t then w t else 0)) := by
      apply List.map_congr_left
      intro t _
      simp only [List.countP_cons,Nat.mul_add]
      split <;> simp_all
    rw [he,sum_add,ih (fun y hy => hc y (by simp [hy])),
      sum_single keys (key x) w hn (hc x (by simp))]
    simp [Nat.add_comm]

/-- Scale selected incidences by K and bound by the full population plus
    at most K times the sum of the type weights. -/
theorem weighted_type_bound [BEq β] [LawfulBEq β] (xs : List α) (keys : List β)
    (key : α → β) (w : β → Nat) (sel : α → Bool) (K : Nat)
    (hn : keys.Nodup) (hc : ∀ x ∈ xs, key x ∈ keys)
    (hb : ∀ t ∈ keys, K*xs.countP (fun x => key x == t && sel x) ≤
      xs.countP (fun x => key x == t)+K) :
    K*((xs.filter sel).map fun x => w (key x)).sum ≤
      (xs.map fun x => w (key x)).sum+K*(keys.map w).sum := by
  have hp := weighted_partition (xs.filter sel) keys key w hn
    (fun x hx => hc x ((List.mem_filter.mp hx).1))
  rw [← hp, ← sum_mul]
  have he : (keys.map fun t => K*(w t*(xs.filter sel).countP (fun x => key x == t))) =
      keys.map (fun t => w t*(K*xs.countP (fun x => key x == t && sel x))) := by
    apply List.map_congr_left
    intro t _
    rw [List.countP_filter]; ac_rfl
  rw [he]
  calc
    _ ≤ (keys.map fun t => w t*(xs.countP (fun x => key x == t)+K)).sum :=
      sum_mono _ _ _ (fun t ht => Nat.mul_le_mul_left _ (hb t ht))
    _ = _ := by
      simp only [Nat.mul_add]
      rw [sum_add, weighted_partition xs keys key w hn hc]
      have he' : (keys.map fun t => w t*K) = keys.map (fun t => K*w t) := by
        apply List.map_congr_left; intro t _; exact Nat.mul_comm _ _
      rw [he',sum_mul]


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

private theorem sum_cap (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ c*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

/-- Every member of an occurring reader type contributes at most three
    incidences to the selected variable address. -/
theorem pred_type_length (g u : Nat) (row : List Nat) :
    (predType g u row).length = row.length := by
  simp [predType]

theorem pred_type_multiplicity (g u : Nat) (row : List Nat) (v : Address) :
    (predType g u row).countP (· == v) = row.countP (fun j => vertexColor g u j == v) := by
  unfold predType
  rw [(List.mergeSort_perm _ _).countP_eq,List.countP_map]
  rfl

/-- The actual weighted incidence load at a reader address, measured on
    indexed rows, is bounded by total incidences to v plus type slack. -/
theorem indexed_pair_load_bound (g u : Nat) (rows : List (List Nat)) (v w : Address)
    (hg : 0 < g) (hr : ∀ row ∈ rows, row.length ≤ 3) :
    g^u * (((rows.zipIdx).filter (fun z => vertexColor g u
      ((rows.take z.2).countP (fun r => predType g u r == predType g u z.1)) == w)).map
        (fun z => z.1.countP (fun j => vertexColor g u j == v))).sum ≤
      ((rows.zipIdx).map (fun z => z.1.countP (fun j => vertexColor g u j == v))).sum +
      3*g^u*(rows.map (predType g u)).eraseDups.length := by
  let keys := (rows.map (predType g u)).eraseDups
  let key := fun z : List Nat × Nat => predType g u z.1
  let weight := fun T : List Address => T.countP (· == v)
  let sel := fun z : List Nat × Nat => vertexColor g u
    ((rows.take z.2).countP (fun r => predType g u r == predType g u z.1)) == w
  have hm : ∀ z ∈ rows.zipIdx, z.1 ∈ rows := by
    intro ⟨row,i⟩ hz
    have h := List.mem_zipIdx hz
    simp only [Nat.zero_add,Nat.sub_zero] at h
    rw [h.2.2]
    exact List.getElem_mem h.2.1
  have hc : ∀ z ∈ rows.zipIdx, key z ∈ keys := by
    intro z hz
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨z.1,hm z hz,rfl⟩
  have hb : ∀ T ∈ keys, g^u*rows.zipIdx.countP (fun z => key z == T && sel z) ≤
      rows.zipIdx.countP (fun z => key z == T)+g^u := by
    intro T _
    have h := pred_type_scaled_bound g u rows T w hg
    have he : rows.zipIdx.countP (fun z => key z == T) =
        rows.countP (fun r => predType g u r == T) := by
      simpa [key] using pred_type_count g u rows T (fun _ => true)
    rw [he]
    exact h
  have h := weighted_type_bound rows.zipIdx keys key weight sel (g^u)
    (dedup_nodup _) hc hb
  have hw : (keys.map weight).sum ≤ 3*keys.length := by
    apply sum_cap
    intro T hT
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hT)
    exact Nat.le_trans List.countP_le_length (by rw [pred_type_length]; exact hr row hrow)
  have hmul := Nat.mul_le_mul_left (g^u) hw
  have he : g^u*(3*keys.length) = 3*g^u*keys.length := by ac_rfl
  rw [he] at hmul
  have hmap (xs : List (List Nat × Nat)) : xs.map (fun z => weight (key z)) =
      xs.map (fun z => z.1.countP (fun j => vertexColor g u j == v)) := by
    apply List.map_congr_left
    intro z _
    exact pred_type_multiplicity g u z.1 v
  rw [hmap,hmap] at h
  exact Nat.le_trans h (Nat.add_le_add_left hmul _)


private theorem vertex_get (g u n j : Nat) (hj : j < n) :
    ((List.range n).map (vertexColor g u))[j]! = vertexColor g u j := by
  rw [getElem!_pos _ _ (by simpa using hj),List.getElem_map,List.getElem_range]

private theorem reader_get (g u : Nat) (rows : List (List Nat)) (z : List Nat × Nat)
    (hz : z ∈ rows.zipIdx) : (predColors g u rows)[z.2]! =
      vertexColor g u ((rows.take z.2).countP (fun r => predType g u r == predType g u z.1)) := by
  obtain ⟨row,i⟩ := z
  have h := List.mem_zipIdx hz
  simp only [Nat.zero_add,Nat.sub_zero] at h
  unfold predColors
  rw [getElem!_pos _ _ (by simpa using h.2.1),List.getElem_map,List.getElem_zipIdx]
  simp only [Nat.zero_add]
  rw [← h.2.2]

private theorem sum_filter (xs : List α) (sel : α → Bool) (f : α → Nat) :
    ((xs.filter sel).map f).sum = (xs.map fun x => if sel x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : sel x <;> simp [h,ih]

/-- Connect the weighted indexed-row proof to the actual pairOf edge count. -/
theorem edge_pair_count (g u n : Nat) (rows : List (List Nat)) (v w : Address)
    (hr : ∀ row ∈ rows, ∀ j ∈ row, j < n) :
    (edges rows).countP (fun e => pairOf ((List.range n).map (vertexColor g u))
      (predColors g u rows) e == (v,w)) =
    (((rows.zipIdx).filter (fun z => vertexColor g u
      ((rows.take z.2).countP (fun r => predType g u r == predType g u z.1)) == w)).map
      (fun z => z.1.countP (fun j => vertexColor g u j == v))).sum := by
  unfold edges
  rw [List.countP_flatMap,sum_filter]
  congr 1
  apply List.map_congr_left
  intro z hz
  have h := List.mem_zipIdx (show (z.1,z.2) ∈ rows.zipIdx from hz)
  simp only [Nat.zero_add,Nat.sub_zero] at h
  have hm : z.1 ∈ rows := by rw [h.2.2]; exact List.getElem_mem h.2.1
  simp only [Function.comp_apply,List.countP_map]
  have he : z.1.countP ((fun e => pairOf ((List.range n).map (vertexColor g u))
      (predColors g u rows) e == (v,w)) ∘ fun j => (z.2,j)) =
      z.1.countP (fun j => (vertexColor g u j == v) &&
        (vertexColor g u ((rows.take z.2).countP
          (fun r => predType g u r == predType g u z.1)) == w)) := by
    apply List.countP_congr
    intro j hj
    simp only [Function.comp_apply,pairOf,vertex_get _ _ _ _ (hr z.1 hm j hj),reader_get _ _ _ _ hz]
    simp [Prod.mk.injEq]
  rw [he]
  split <;> simp_all

/-- The full unselected incidence count to a variable color is exactly the
    sum of the reader-neighborhood multiplicities. -/
theorem edge_color_count (g u : Nat) (rows : List (List Nat)) (v : Address) :
    (edges rows).countP (fun e => vertexColor g u e.2 == v) =
      ((rows.zipIdx).map (fun z => z.1.countP (fun j => vertexColor g u j == v))).sum := by
  unfold edges
  rw [List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro z _
  simp [List.countP_map,Function.comp_def]

private theorem sum_filter_const (xs : List α) (p : α → Bool) (c : Nat) :
    (xs.map fun x => if p x then c else 0).sum = c*xs.countP p := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.mul_add,Nat.add_comm]

/-- Exact count on an integral number of full periods. -/
theorem count_full_periods (p : Nat → Bool) (K r : Nat)
    (hp : ∀ j, p (K+j) = p j) :
    (List.range (K*r)).countP p = r*(List.range K).countP p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (K*r) K, List.range_add, List.countP_append,List.countP_map]
    have he : (List.range (K*r)).countP (p ∘ (K+·)) = (List.range (K*r)).countP p := by
      apply List.countP_congr
      intro j _
      exact Iff.of_eq (congrArg (· = true) (hp j))
    rw [he,ih,Nat.succ_mul,Nat.add_comm]

/-- Ceiling rather than floor-plus-one: no slack when n is a full period. -/
theorem fullAddress_count_ceil (g u n : Nat) (w : Address) (hg : 0 < g) :
    (List.range n).countP (fun j => vertexColor g u j == w) ≤ (n+g^u-1)/(g^u) := by
  let K := g^u
  let p := fun j => vertexColor g u j == w
  let r := (n+K-1)/K
  have hK : 0 < K := Nat.pow_pos hg
  have hcover : n ≤ K*r := by
    have he := Nat.div_add_mod (n+K-1) K
    have hm := Nat.mod_lt (n+K-1) hK
    dsimp [r]
    omega
  have hp : ∀ j, p (K+j) = p j := by
    intro j
    dsimp [p,vertexColor,K]
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  have hone : (List.range K).countP p ≤ 1 := by
    apply count_unique_range
    intro i j hi hj hpi hpj
    have he : vertexColor g u i = vertexColor g u j :=
      (beq_iff_eq.mp hpi).trans (beq_iff_eq.mp hpj).symm
    unfold vertexColor at he
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
    exact digits_injective g u i j hg hi hj he
  have hfull := count_full_periods p K r hp
  have hmono : (List.range n).countP p ≤ (List.range (K*r)).countP p := by
    have he : K*r = n+(K*r-n) := by omega
    rw [he,List.range_add,List.countP_append]
    omega
  exact Nat.le_trans hmono (hfull ▸ (by simpa using Nat.mul_le_mul_left r hone))

/-- Aggregate the actual per-variable degree bound over the selected color. -/
theorem edge_color_degree_bound (g u n : Nat) (rows : List (List Nat)) (v : Address)
    (hg : 0 < g) (hr : ∀ e ∈ edges rows, e.2 < n)
    (hd : ∀ j < n, (edges rows).countP (fun e => e.2 == j) ≤ 3) :
    (edges rows).countP (fun e => vertexColor g u e.2 == v) ≤ 3*((n+g^u-1)/(g^u)) := by
  let es := (edges rows).filter (fun e => vertexColor g u e.2 == v)
  let keys := List.range n
  have hp := weighted_partition es keys Prod.snd (fun _ => 1) List.nodup_range
    (fun e he => List.mem_range.mpr (hr e (List.mem_filter.mp he).1))
  have hone (xs : List Edge) : (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.add_comm]
  have hsum : (keys.map fun j => es.countP (fun e => e.2 == j)).sum = es.length := by
    simpa [hone] using hp
  have hle : ∀ j ∈ keys, es.countP (fun e => e.2 == j) ≤
      if vertexColor g u j == v then 3 else 0 := by
    intro j hj
    rw [List.countP_filter]
    by_cases h : vertexColor g u j == v
    · simp only [h,ite_true]
      have he : (edges rows).countP (fun e => e.2 == j && vertexColor g u e.2 == v) =
          (edges rows).countP (fun e => e.2 == j) := by
        apply List.countP_congr
        intro e _
        by_cases he : e.2 = j <;> simp_all
      rw [he]; exact hd j (List.mem_range.mp hj)
    · simp only [h]
      apply Nat.le_of_eq
      apply List.countP_eq_zero.mpr
      intro e _
      by_cases he : e.2 = j <;> simp_all
  have hh := sum_mono keys _ _ hle
  rw [hsum,sum_filter_const] at hh
  have hbound := fullAddress_count_ceil g u n v hg
  rw [List.countP_eq_length_filter]
  exact Nat.le_trans hh (Nat.mul_le_mul_left 3 hbound)

/-- Combined load inequality for the exact edges and colors used by place.
    The exact ceiling agrees with balanceOK. -/
theorem edge_pair_load_bound (g u n : Nat) (rows : List (List Nat)) (v w : Address)
    (hg : 0 < g) (hr : ∀ row ∈ rows, row.length ≤ 3)
    (hv : ∀ row ∈ rows, ∀ j ∈ row, j < n)
    (hd : ∀ j < n, (edges rows).countP (fun e => e.2 == j) ≤ 3) :
    g^u*(edges rows).countP (fun e => pairOf ((List.range n).map (vertexColor g u))
      (predColors g u rows) e == (v,w)) ≤
      3*((n+g^u-1)/(g^u))+3*g^u*(rows.map (predType g u)).eraseDups.length := by
  rw [edge_pair_count g u n rows v w hv]
  have h := indexed_pair_load_bound g u rows v w hg hr
  rw [← edge_color_count] at h
  have he : ∀ e ∈ edges rows, e.2 < n := by
    intro e he
    obtain ⟨z,hz,hmem⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmem
    have h := List.mem_zipIdx (show (z.1,z.2) ∈ rows.zipIdx from hz)
    simp only [Nat.zero_add,Nat.sub_zero] at h
    have hm : z.1 ∈ rows := by rw [h.2.2]; exact List.getElem_mem h.2.1
    exact hv z.1 hm j hj
  exact Nat.le_trans h (Nat.add_le_add_right (edge_color_degree_bound g u n rows v hg he hd) _)


/-- The allocator preserves the incidence list, regardless of capacity. -/
theorem place_edges (g k n : Nat) (rows : List (List Nat)) :
    (place g k n rows).slots.map Slot.edge = edges rows := by
  unfold place
  simp only [List.map_map]
  exact List.zipIdx_map_fst _ _

private theorem fold_max_scaled (xs : List Nat) (K cap acc : Nat)
    (ha : K*acc ≤ cap) (hx : ∀ x ∈ xs, K*x ≤ cap) :
    K*(xs.foldl max acc) ≤ cap := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    apply ih
    · have h := hx x (by simp)
      rcases Nat.le_total acc x with hax | hxa
      · simpa [Nat.max_eq_right hax] using h
      · simpa [Nat.max_eq_left hxa] using ha
    · intro y hy; exact hx y (by simp [hy])

/-- Exact first quantitative conjunct of balanceOK on the actual place. -/
theorem place_peak_bound (g k n : Nat) (rows : List (List Nat)) (hg : 0 < g)
    (hv : validGraph n rows = true) :
    let p := place g k n rows
    let K := p.g^(2*p.k)
    let types := (rows.map (predType p.g (2*p.k))).eraseDups.length
    let pairs := p.slots.map (fun s => pairOf p.variables p.predicates s.edge)
    let peak := (pairs.eraseDups.map (fun a => pairs.countP (· == a))).foldl max 0
    K*peak ≤ 3*((n+K-1)/K)+3*K*types := by
  have h := Bool.and_eq_true_iff.mp hv
  have hr : ∀ row ∈ rows, row.length ≤ 3 := by
    intro row hm
    have hrow := List.all_eq_true.mp h.1 row hm
    simp at hrow
    exact hrow.1.1
  have hi : ∀ row ∈ rows, ∀ j ∈ row, j < n := by
    intro row hm j hj
    have hrow := List.all_eq_true.mp h.1 row hm
    simp at hrow
    exact hrow.2 j hj
  have hd : ∀ j < n, (edges rows).countP (fun e => e.2 == j) ≤ 3 := by
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))
  dsimp only
  let p := place g k n rows
  let K := g^(2*k)
  let pairs := p.slots.map (fun s => pairOf p.variables p.predicates s.edge)
  have he : pairs = (edges rows).map (pairOf p.variables p.predicates) := by
    rw [← place_edges g k n rows,List.map_map]
    rfl
  change K*((pairs.eraseDups.map (fun a => pairs.countP (· == a))).foldl max 0) ≤ _
  apply fold_max_scaled
  · simp
  · intro x hx
    obtain ⟨⟨v,w⟩,_,rfl⟩ := List.mem_map.mp hx
    rw [he,List.countP_map]
    exact edge_pair_load_bound g (2*k) n rows v w hg hr hi hd

example : (edges [[0,1],[1,0]]).countP (fun e => e.2 == 0) = 2 := by decide
#eval balanceOK 4 [[0,1],[1,2],[2,3],[3,0]]
    (place 2 1 4 [[0,1],[1,2],[2,3],[3,0]])

#print axioms weighted_partition
#print axioms weighted_type_bound
#print axioms pred_type_multiplicity
#print axioms indexed_pair_load_bound
#print axioms edge_pair_count
#print axioms edge_color_count
#print axioms count_full_periods
#print axioms fullAddress_count_ceil
#print axioms edge_color_degree_bound
#print axioms edge_pair_load_bound
#print axioms place_edges
#print axioms place_peak_bound
end GIR.Embedding
