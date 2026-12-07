import GirAdviceFibres

/-! Proof-only Cartesian enumeration and exact runtime fold correspondence. -/
namespace GIR.Counting

def choiceWords : List (List α) → List (List α)
  | [] => [[]]
  | dom::ds => dom.flatMap fun v => (choiceWords ds).map (v :: ·)

private theorem fold_flatMap (xs : List α) (g : α → List β) (f : γ → β → γ)
    (z : γ) :
    (xs.flatMap g).foldl f z = xs.foldl (fun a x => (g x).foldl f a) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.foldl_append,ih]

/-- The proof enumeration is never constructed by the running algorithm. -/
theorem foldChoices_spec (f : List α → β → β) (ds : List (List α))
    (acc : List α) (z : β) :
    foldChoices f ds acc z =
      (choiceWords ds).foldl (fun a w => f (acc.reverse ++ w) a) z := by
  induction ds generalizing acc z with
  | nil => simp [foldChoices,choiceWords]
  | cons dom ds ih =>
    simp only [foldChoices,choiceWords,fold_flatMap,List.foldl_map]
    congr 1
    funext a v
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem mem_choiceWords_cons (dom : List α) (ds : List (List α)) (v : α)
    (w : List α) :
    v::w ∈ choiceWords (dom::ds) ↔ v ∈ dom ∧ w ∈ choiceWords ds := by
  constructor
  · intro h
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
    have h := List.cons.inj he
    exact ⟨h.1 ▸ hu,h.2 ▸ ht⟩
  · rintro ⟨hv,hw⟩
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨w,hw,rfl⟩⟩

theorem choiceWords_length (ds : List (List α)) (w : List α)
    (h : w ∈ choiceWords ds) : w.length = ds.length := by
  induction ds generalizing w with
  | nil =>
    have he : w = [] := by simpa [choiceWords] using h
    simp [he]
  | cons dom ds ih =>
    obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    simp [ih t ht]

private theorem nodup_cons_map (v : α) (ws : List (List α)) (h : ws.Nodup) :
    (ws.map (v :: ·)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp h).imp (fun hn he => hn (List.cons.inj he).2)

theorem choiceWords_nodup (ds : List (List α))
    (h : ∀ d ∈ ds, d.Nodup) : (choiceWords ds).Nodup := by
  induction ds with
  | nil => simp [choiceWords]
  | cons dom ds ih =>
    have hd := h dom (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    have aux (xs : List α) (hn : xs.Nodup) :
        (xs.flatMap fun v => (choiceWords ds).map (v :: ·)).Nodup := by
      induction xs with
      | nil => simp
      | cons v xs ihx =>
        rw [List.flatMap_cons,List.nodup_append]
        have hh := List.nodup_cons.mp hn
        refine ⟨nodup_cons_map v _ ht,ihx hh.2,?_⟩
        intro a ha b hb he
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hb
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
        exact hh.1 ((List.cons.inj he).1.symm ▸ hu)
    exact aux dom hd

theorem choiceWords_append_mem (ds es : List (List α)) (v w : List α)
    (hv : v ∈ choiceWords ds) (hw : w ∈ choiceWords es) :
    v++w ∈ choiceWords (ds++es) := by
  induction ds generalizing v with
  | nil =>
    have he : v = [] := by simpa [choiceWords] using hv
    subst v
    exact hw
  | cons d ds ih =>
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact (mem_choiceWords_cons d (ds++es) a (t++w)).mpr ⟨ha,ih t ht⟩

/-- A public rectangular flat word is recovered by concatenating unpack. -/
theorem unpack_flatten (width n : Nat) (xs : List Int)
    (hl : xs.length = n*width) : (unpack width n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => simp at hl; simp [unpack,hl]
  | succ n ih =>
    have hd : (xs.drop width).length = n*width := by
      rw [List.length_drop,hl,Nat.succ_mul]
      omega
    simp only [unpack,List.flatten_cons,ih _ hd,List.take_append_drop]

theorem unpack_length (width n : Nat) (xs : List Int) :
    (unpack width n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

theorem unpack_width (width n : Nat) (xs : List Int)
    (hl : xs.length = n*width) : ∀ b ∈ unpack width n xs, b.length = width := by
  induction n generalizing xs with
  | zero => simp [unpack]
  | succ n ih =>
    intro b hb
    have hd : (xs.drop width).length = n*width := by
      rw [List.length_drop,hl,Nat.succ_mul]
      omega
    rcases List.mem_cons.mp hb with h | h
    · rw [h,List.length_take,hl,Nat.succ_mul]
      omega
    · exact ih _ hd b h

theorem unpack_rectangular (width : Nat) (bs : Hints)
    (h : ∀ b ∈ bs, b.length = width) :
    unpack width bs.length bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hw := h b (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons,List.flatten_cons,unpack]
    have takeEq : (b++bs.flatten).take width = b := by
      rw [← hw]
      simp
    have dropEq : (b++bs.flatten).drop width = bs.flatten := by
      rw [← hw]
      simp
    rw [takeEq,dropEq,ht]

private theorem nodup_map_on (xs : List α) (f : α → β) (hn : xs.Nodup)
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

private theorem domain_nodup (n : Nat) : ((List.range (n+1)).map Int.ofNat).Nodup := by
  apply nodup_map_on _ _ List.nodup_range
  intro x _ y _ he
  exact Int.ofNat.inj he

theorem hintDomains_nodup (p : Prepared) : ∀ d ∈ hintDomains p, d.Nodup := by
  intro d hd
  unfold hintDomains at hd
  obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp hd
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  exact domain_nodup b.length

theorem hintDomains_length (p : Prepared) :
    (hintDomains p).length = p.blocks.length*p.keys.length := by
  unfold hintDomains
  induction p.blocks with
  | nil => simp
  | cons b bs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

/-- Advice enumeration in the exact public order and shape. -/
def adviceChoices (p : Prepared) : List Hints :=
  (choiceWords (hintDomains p)).map (unpack p.keys.length p.blocks.length)

theorem adviceChoices_nodup (p : Prepared) : (adviceChoices p).Nodup := by
  unfold adviceChoices
  apply nodup_map_on _ _ (choiceWords_nodup _ (hintDomains_nodup p))
  intro x hx y hy he
  have hlx := (choiceWords_length _ _ hx).trans (hintDomains_length p)
  have hly := (choiceWords_length _ _ hy).trans (hintDomains_length p)
  have hx' := unpack_flatten p.keys.length p.blocks.length x hlx
  have hy' := unpack_flatten p.keys.length p.blocks.length y hly
  rw [he,hy'] at hx'
  exact hx'.symm

theorem adviceChoices_shape (p : Prepared) (eta : Hints) (h : eta ∈ adviceChoices p) :
    HintsShape p eta := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
  have hl := (choiceWords_length _ _ hx).trans (hintDomains_length p)
  refine ⟨unpack_length _ _ _,?_⟩
  intro j hj
  rw [getElem!_pos _ j hj]
  exact unpack_width _ _ _ hl _ (List.getElem_mem hj)

private theorem hintWord_mem (keys : List GIR.RobustRetrieval.Mask) (b : List GIR.Embedding.Slot)
    (x : Nat → Bool) (side : GIR.Embedding.Slot → Bool) :
    hintVector keys b x side ∈
      choiceWords (keys.map fun _ => (List.range (b.length+1)).map Int.ofNat) := by
  induction keys with
  | nil => simp [hintVector,choiceWords]
  | cons u keys ih =>
    simp only [hintVector,List.map_cons]
    apply (mem_choiceWords_cons _ _ _ _).mpr
    refine ⟨?_,ih⟩
    apply List.mem_map.mpr
    refine ⟨(b.filter fun s => side s && GIR.RobustRetrieval.disjoint u s.mask &&
        x s.edge.2).length,?_,rfl⟩
    exact List.mem_range.mpr (Nat.lt_succ_of_le (List.length_filter_le _ _))

private theorem hintFlat_mem (keys : List GIR.RobustRetrieval.Mask)
    (bs : List (List GIR.Embedding.Slot)) (x : Nat → Bool)
    (side : GIR.Embedding.Slot → Bool) :
    (bs.map fun b => hintVector keys b x side).flatten ∈
      choiceWords (bs.flatMap fun b => keys.map fun _ =>
        (List.range (b.length+1)).map Int.ofNat) := by
  induction bs with
  | nil => simp [choiceWords]
  | cons b bs ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_cons]
    exact choiceWords_append_mem _ _ _ _ (hintWord_mem keys b x side) ih

theorem sideAdvice_mem (p : Prepared) (x : Nat → Bool)
    (side : GIR.Embedding.Slot → Bool) :
    (p.blocks.map fun b => hintVector p.keys b x side) ∈ adviceChoices p := by
  let bs := p.blocks.map fun b => hintVector p.keys b x side
  change bs ∈ adviceChoices p
  have hw : ∀ b ∈ bs, b.length = p.keys.length := by
    intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    simp [hintVector]
  have hl : bs.length = p.blocks.length := by simp [bs]
  apply List.mem_map.mpr
  refine ⟨bs.flatten,hintFlat_mem p.keys p.blocks x side,?_⟩
  rw [← hl]
  exact unpack_rectangular _ _ hw

theorem preparedAdvice_mem (p : Prepared) (x : Nat → Bool) :
    preparedAdvice p x ∈ adviceChoices p := sideAdvice_mem p x (fun _ => true)

theorem splitAdvice_mem (p : Prepared) (axis : Nat) (x : Nat → Bool) :
    splitAdvice p axis x ∈ adviceChoices p :=
  sideAdvice_mem p x (fun t => !t.mask[axis]!)

/-- The actual streaming loop is a fold over precisely this list. -/
theorem foldAdvice_spec (p : Prepared) (f : Hints → β → β) (z : β) :
    foldChoices (fun w a => f (unpack p.keys.length p.blocks.length w) a)
        (hintDomains p) [] z =
      (adviceChoices p).foldl (fun a eta => f eta a) z := by
  rw [foldChoices_spec]
  simp [adviceChoices,List.foldl_map]

#print axioms foldChoices_spec
#print axioms choiceWords_length
#print axioms choiceWords_nodup
#print axioms choiceWords_append_mem
#print axioms unpack_flatten
#print axioms unpack_rectangular
#print axioms adviceChoices_nodup
#print axioms adviceChoices_shape
#print axioms preparedAdvice_mem
#print axioms splitAdvice_mem
#print axioms foldAdvice_spec


/-- Membership in a duplicate-free enumeration gives multiplicity exactly one. -/
theorem countP_single_of_nodup [BEq α] [LawfulBEq α] (xs : List α) (x : α)
    (hn : xs.Nodup) (hx : x ∈ xs) : xs.countP (fun y => y == x) = 1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have h := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      have hz : ys.countP (fun y => y == x) = 0 := by
        apply List.countP_eq_zero.mpr
        intro z hz
        have hne : z ≠ x := fun he => h.1 (he ▸ hz)
        simp [hne]
      simp [hz]
    · have hne : y ≠ x := fun he => h.1 (he.symm ▸ ht)
      simp [hne,ih h.2 ht]

theorem preparedAdvice_once (p : Prepared) (x : Nat → Bool) :
    (adviceChoices p).countP (fun eta => eta == preparedAdvice p x) = 1 :=
  countP_single_of_nodup _ _ (adviceChoices_nodup p) (preparedAdvice_mem p x)

theorem splitAdvice_once (p : Prepared) (axis : Nat) (x : Nat → Bool) :
    (adviceChoices p).countP (fun gamma => gamma == splitAdvice p axis x) = 1 :=
  countP_single_of_nodup _ _ (adviceChoices_nodup p) (splitAdvice_mem p axis x)

/-- The actual local check predicate recognizes precisely the genuine pair
    within the runtime's two enumeration domains. -/
theorem enumerated_checks_iff (p : Prepared) (h : AdviceSides p)
    (eta gamma : Hints) (he : eta ∈ adviceChoices p) (hg : gamma ∈ adviceChoices p)
    (axis : Nat) (ha : axis < 2*p.placement.k) (x : Nat → Bool) :
    ((List.range p.placement.g).all (fun color =>
      localChecks p eta gamma axis color x)) = true ↔
      eta = preparedAdvice p x ∧ gamma = splitAdvice p axis x := by
  rw [← localChecks_iff_genuine p h eta gamma (adviceChoices_shape p eta he)
    (adviceChoices_shape p gamma hg) axis ha x]
  simp [List.all_eq_true,List.mem_range]

theorem genuine_gamma_once (p : Prepared) (h : AdviceSides p) (axis : Nat)
    (ha : axis < 2*p.placement.k) (x : Nat → Bool) :
    (adviceChoices p).countP (fun gamma =>
      (List.range p.placement.g).all (fun color =>
        localChecks p (preparedAdvice p x) gamma axis color x)) = 1 := by
  rw [← splitAdvice_once p axis x]
  apply List.countP_congr
  intro gamma hg
  rw [enumerated_checks_iff p h _ _ (preparedAdvice_mem p x) hg axis ha x]
  simp

#print axioms countP_single_of_nodup
#print axioms preparedAdvice_once
#print axioms splitAdvice_once
#print axioms enumerated_checks_iff
#print axioms genuine_gamma_once

end GIR.Counting
