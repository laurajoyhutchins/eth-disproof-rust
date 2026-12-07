import GirMaskOwnership

/-! Support invariants of the actual sparse representation and selection truncation. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def Supported (P : Exponent → Prop) (p : Poly) : Prop :=
  ∀ t ∈ p, P t.1

theorem supported_mono {P Q : Exponent → Prop} {p : Poly}
    (h : Supported P p) (hm : ∀ e, P e → Q e) : Supported Q p :=
  fun t ht => hm t.1 (h t ht)

theorem supported_insert (P : Exponent → Prop) (e : Exponent) (c : Int) (p : Poly)
    (he : P e) (hp : Supported P p) : Supported P (insertTerm e c p) := by
  induction p with
  | nil =>
    by_cases hc : c = 0 <;> simp [insertTerm,hc,Supported,he]
  | cons t ts ih =>
    rcases t with ⟨f,v⟩
    have hf := hp (f,v) (by simp)
    have ht : Supported P ts := fun t ht => hp t (by simp [ht])
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0 <;> simp [insertTerm,hz,Supported] at *
      · exact ht
      · exact ⟨he,ht⟩
    · have hh := ih ht
      simp only [insertTerm,beq_iff_eq,h,ite_false,Supported,List.mem_cons]
      intro t hmem
      rcases hmem with rfl | hmem
      · exact hf
      · exact hh t hmem

theorem supported_add (P : Exponent → Prop) (p q : Poly)
    (hp : Supported P p) (hq : Supported P q) : Supported P (add p q) := by
  unfold add
  induction q generalizing p with
  | nil => exact hp
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons]
    exact ih _ (supported_insert P e c p (hq (e,c) (by simp)) hp)
      (fun t ht => hq t (by simp [ht]))

theorem supported_neg (P : Exponent → Prop) (p : Poly)
    (hp : Supported P p) : Supported P (neg p) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact hp s hs

theorem supported_scalar (P : Exponent → Prop) (u : Nat) (z : Int)
    (h : P (List.replicate u 0)) : Supported P (scalar u z) :=
  supported_insert P _ _ [] h (by intro t ht; simp at ht)

private theorem supported_mulRow (P Q R : Exponent → Prop) (e : Exponent)
    (c : Int) (q acc : Poly) (he : P e) (hq : Supported Q q)
    (ha : Supported R acc)
    (h : ∀ e f, P e → Q f → R (List.zipWith (·+·) e f)) :
    Supported R (q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) := by
  induction q generalizing acc with
  | nil => exact ha
  | cons t ts ih =>
    rcases t with ⟨f,v⟩
    simp only [List.foldl_cons]
    exact ih _ (fun t ht => hq t (by simp [ht]))
      (supported_insert R _ _ _ (h e f he (hq (f,v) (by simp))) ha)

theorem supported_mul (P Q R : Exponent → Prop) (p q : Poly)
    (hp : Supported P p) (hq : Supported Q q)
    (h : ∀ e f, P e → Q f → R (List.zipWith (·+·) e f)) :
    Supported R (mul p q) := by
  have aux (ps acc : Poly) (hp : Supported P ps) (ha : Supported R acc) :
      Supported R (ps.foldl (fun a (e,c) => q.foldl
        (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) := by
    induction ps generalizing acc with
    | nil => exact ha
    | cons t ts ih =>
      rcases t with ⟨e,c⟩
      simp only [List.foldl_cons]
      exact ih _ (fun t ht => hp t (by simp [ht]))
        (supported_mulRow P Q R e c q acc (hp (e,c) (by simp)) hq ha h)
  exact aux p [] hp (by intro t ht; simp at ht)

/-- A graded support property composes over actual products, even when
    coefficients cancel. The grade is a natural-number resource. -/
theorem supported_fold_product (P : Nat → Exponent → Prop)
    (hadd : ∀ a b e f, P a e → P b f → P (a+b) (List.zipWith (·+·) e f))
    (xs : List α) (f : α → Poly) (b : α → Nat)
    (h : ∀ x ∈ xs, Supported (P (b x)) (f x))
    (acc : Poly) (a : Nat) (ha : Supported (P a) acc) :
    Supported (P (a+(xs.map b).sum)) ((xs.map f).foldl mul acc) := by
  induction xs generalizing acc a with
  | nil => simpa using ha
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,List.sum_cons]
    have hh := ih (fun y hy => h y (by simp [hy])) (mul acc (f x)) (a+b x)
      (supported_mul _ _ _ _ _ ha (h x (by simp)) (hadd a (b x)))
    simpa only [Nat.add_assoc] using hh

theorem supported_product (P : Nat → Exponent → Prop) (u : Nat)
    (hz : P 0 (List.replicate u 0))
    (hadd : ∀ a b e f, P a e → P b f → P (a+b) (List.zipWith (·+·) e f))
    (xs : List α) (f : α → Poly) (b : α → Nat)
    (h : ∀ x ∈ xs, Supported (P (b x)) (f x)) :
    Supported (P ((xs.map b).sum)) (product u (xs.map f)) := by
  unfold product
  simpa only [Nat.zero_add] using
    supported_fold_product P hadd xs f b h (scalar u 1) 0 (supported_scalar _ _ _ hz)

theorem zip_add_width (e f : Exponent) (u : Nat)
    (he : e.length = u) (hf : f.length = u) :
    (List.zipWith (·+·) e f).length = u := by simp [List.length_zipWith,he,hf]

theorem zip_add_degree (e f : Exponent) (h : e.length = f.length) :
    (List.zipWith (·+·) e f).sum = e.sum+f.sum := by
  induction e generalizing f with
  | nil => cases f <;> simp_all
  | cons d ds ih =>
    cases f with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons,List.sum_cons,ih vs h]
      omega

theorem zip_add_coordinate (e f : Exponent) (axis : Nat)
    (he : axis < e.length) (hf : axis < f.length) :
    (List.zipWith (·+·) e f)[axis]! = e[axis]!+f[axis]! := by
  induction e generalizing f axis with
  | nil => simp at he
  | cons d ds ih =>
    cases f with
    | nil => simp at hf
    | cons v vs =>
      cases axis with
      | zero => rfl
      | succ a =>
        simpa only [List.zipWith_cons_cons,List.getElem!_cons_succ] using
          ih vs a (by simpa using he) (by simpa using hf)

def Lower (u axis b : Nat) (e : Exponent) : Prop :=
  e.length = u ∧ b ≤ e[axis]!

def Upper (u b : Nat) (e : Exponent) : Prop :=
  e.length = u ∧ e.sum ≤ b

theorem lower_add (u axis : Nat) (ha : axis < u) (a b : Nat) (e f : Exponent)
    (he : Lower u axis a e) (hf : Lower u axis b f) :
    Lower u axis (a+b) (List.zipWith (·+·) e f) := by
  refine ⟨zip_add_width e f u he.1 hf.1,?_⟩
  rw [zip_add_coordinate e f axis (by rw [he.1]; exact ha) (by rw [hf.1]; exact ha)]
  exact Nat.add_le_add he.2 hf.2

theorem upper_add (u a b : Nat) (e f : Exponent)
    (he : Upper u a e) (hf : Upper u b f) :
    Upper u (a+b) (List.zipWith (·+·) e f) := by
  refine ⟨zip_add_width e f u he.1 hf.1,?_⟩
  rw [zip_add_degree e f (he.1.trans hf.1.symm)]
  exact Nat.add_le_add he.2 hf.2

theorem lower_product (u axis : Nat) (ha : axis < u) (xs : List α)
    (f : α → Poly) (b : α → Nat)
    (h : ∀ x ∈ xs, Supported (Lower u axis (b x)) (f x)) :
    Supported (Lower u axis ((xs.map b).sum)) (product u (xs.map f)) :=
  supported_product (Lower u axis) u ⟨by simp,by omega⟩ (lower_add u axis ha) xs f b h

theorem upper_product (u : Nat) (xs : List α) (f : α → Poly) (b : α → Nat)
    (h : ∀ x ∈ xs, Supported (Upper u (b x)) (f x)) :
    Supported (Upper u ((xs.map b).sum)) (product u (xs.map f)) :=
  supported_product (Upper u) u
    ⟨by simp,by rw [GIR.IndexedBlocks.sum_replicate_zero]; exact Nat.le_refl 0⟩ (upper_add u) xs f b h

theorem terms_width (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (i : Incidence) (hi : i ∈ p.incidences) (t : LinearTerm) (ht : t ∈ i.terms) :
    t.degree.length = 2*p.placement.k := by
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).1 i hi
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh t ht)).1

/-- The two actual linear parts carry the requested width; a retained
    remote term has positive degree on the selected axis. -/
theorem linearPart_lower (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (eta : Hints) (axis : Nat) (remote : Bool) (i : Incidence)
    (hi : i ∈ p.incidences) (x : Nat → Bool) :
    Supported (Lower (2*p.placement.k) axis (if remote then 1 else 0))
      (linearPart p eta axis remote i x) := by
  let P := Lower (2*p.placement.k) axis (if remote then 1 else 0)
  have aux (ts : List LinearTerm) (acc : Poly) (ht : ∀ t ∈ ts, t ∈ i.terms)
      (hac : Supported P acc) :
      Supported P (ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc) := by
    induction ts generalizing acc with
    | nil => exact hac
    | cons t ts ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun v hv => ht v (by simp [hv]))
      split
      · rename_i hh
        have hr := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
        apply supported_insert _ _ _ _ _ hac
        refine ⟨terms_width p cap hs i hi t (ht t (by simp)),?_⟩
        cases remote <;> simp_all <;> omega
      · exact hac
  unfold linearPart
  dsimp only
  apply aux _ _ (fun _ ht => ht)
  cases hr : remote
  · apply supported_scalar
    exact ⟨by simp,by simp [hr]⟩
  · change Supported P (scalar (2*p.placement.k) 0)
    simp [scalar,insertTerm,Supported]

private theorem sum_map_zero_nat (xs : List α) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_map_one_nat (xs : List α) : (xs.map fun _ => (1 : Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,Nat.add_comm]

/-- Every clause part has the proper width and nonnegative axis degree. -/
theorem clausePart_lower (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (eta : Hints) (axis row : Nat) (ha : axis < 2*p.placement.k)
    (selected : List (Incidence × Bool)) (hi : ∀ z ∈ selected, z.1 ∈ p.incidences)
    (x : Nat → Bool) :
    Supported (Lower (2*p.placement.k) axis 0) (clausePart p eta axis row selected x) := by
  let u := 2*p.placement.k
  let P := Lower u axis 0
  let ins := selected.filter (fun e => e.1.edge.1 == row)
  let f : Incidence × Bool → Poly := fun (i,b) =>
    if b then scalar u (if i.positive then -1 else 1) else
      let l := linearPart p eta axis false i x
      if i.positive then add (scalar u 1) (neg l) else l
  have hscalar (z : Int) : Supported P (scalar u z) :=
    supported_scalar _ _ _ ⟨by simp,by omega⟩
  have hf : ∀ z ∈ ins, Supported P (f z) := by
    rintro ⟨i,b⟩ hz
    have hlin := linearPart_lower p cap hs eta axis false i
      (hi _ (List.mem_filter.mp hz).1) x
    unfold f
    dsimp only
    split
    · exact hscalar _
    · split
      · exact supported_add _ _ _ (hscalar _) (supported_neg _ _ hlin)
      · exact hlin
  have hh := lower_product u axis ha ins f (fun _ => 0) hf
  rw [sum_map_zero_nat] at hh
  have hn := supported_neg P _ hh
  change Supported P (if ins.any Prod.snd then neg (product u (ins.map f))
    else add (scalar u 1) (neg (product u (ins.map f))))
  split
  · exact hn
  · exact supported_add _ _ _ (hscalar _) hn

/-- The per-cluster lower grade is exactly the number of selected remote
    incidence slots assigned to that cluster, not the number of terms. -/
def remoteSlots (p : Prepared) (axis color : Nat) (selected : List (Incidence × Bool)) :=
  selected.filter fun (i,b) => b && p.placement.variables[i.edge.2]![axis]! == color

theorem uncheckedFactor_lower (p : Prepared) (cap : Nat) (hs : supportOK p cap = true)
    (eta : Hints) (axis color : Nat) (ha : axis < 2*p.placement.k)
    (selected : List (Incidence × Bool)) (hi : ∀ z ∈ selected, z.1 ∈ p.incidences)
    (x : Nat → Bool) :
    Supported (Lower (2*p.placement.k) axis (remoteSlots p axis color selected).length)
      (uncheckedFactor p eta axis color selected x) := by
  let u := 2*p.placement.k
  let rows := (List.range p.placement.predicates.length).filter fun i =>
    p.placement.predicates[i]![axis]! == color
  let locals := rows.map (fun i => clausePart p eta axis i selected x)
  let rs := remoteSlots p axis color selected
  let remotes := rs.map (fun (i,_) => linearPart p eta axis true i x)
  have hl : ∀ q ∈ locals, Supported (Lower u axis 0) q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact clausePart_lower p cap hs eta axis i ha selected hi x
  have hr : ∀ q ∈ remotes, Supported (Lower u axis 1) q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact linearPart_lower p cap hs eta axis true z.1 (hi _ (List.mem_filter.mp hz).1) x
  have hbase := lower_product u axis ha locals id (fun _ => 0) hl
  rw [sum_map_zero_nat,List.map_id] at hbase
  have hfold := supported_fold_product (Lower u axis) (lower_add u axis ha)
    remotes id (fun _ => 1) hr (product u locals) 0 hbase
  rw [Nat.zero_add,sum_map_one_nat,List.map_id] at hfold
  change Supported (Lower u axis rs.length) (product u (locals ++ remotes))
  rw [product,List.foldl_append]
  have he : remotes.length = rs.length := by simp [remotes]
  rw [← he]
  exact hfold

private theorem zip_left_mem (xs : List α) (ys : List β) (z : α × β)
    (h : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with he | ht
      · rw [he]; simp
      · exact List.mem_cons_of_mem _ (ih ys ht)

private theorem remote_zip_weight (xs : List α) (w : Mask) (hl : xs.length = w.length) :
    ((xs.zip w).filter Prod.snd).length = weight w := by
  induction xs generalizing w with
  | nil => cases w <;> simp_all [weight]
  | cons a xs ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      have hh := ih w (by simpa using hl)
      cases b <;> simp [weight,hh,Nat.add_comm]

/-- Every true selection bit is assigned to exactly one valid color. -/
theorem remoteSlots_partition (p : Prepared) (n m : Nat) (h : FiniteLocality p n m)
    (axis : Nat) (ha : axis < 2*p.placement.k) (selection : Mask)
    (hl : selection.length = p.incidences.length) :
    ((List.range p.placement.g).map (fun c =>
      (remoteSlots p axis c (p.incidences.zip selection)).length)).sum = weight selection := by
  let selected := p.incidences.zip selection
  let key := fun (z : Incidence × Bool) => p.placement.variables[z.1.edge.2]![axis]!
  have hc : ∀ z ∈ selected.filter Prod.snd, key z ∈ List.range p.placement.g := by
    intro z hz
    have hi := zip_left_mem p.incidences selection z (List.mem_filter.mp hz).1
    apply List.mem_range.mpr
    apply finite_color_bound p n m h z.1.edge.2 axis _ ha
    rw [h.lengths.1]
    exact (h.endpoints z.1 hi).2
  have hp := weighted_partition (selected.filter Prod.snd)
    (List.range p.placement.g) key (fun _ => 1) List.nodup_range hc
  simp only [Nat.one_mul,sum_map_one_nat] at hp
  have he : ((List.range p.placement.g).map (fun c =>
      (remoteSlots p axis c selected).length)) =
      (List.range p.placement.g).map (fun c =>
        (selected.filter Prod.snd).countP (fun z => key z == c)) := by
    apply List.map_congr_left
    intro c _
    unfold remoteSlots
    rw [List.countP_eq_length_filter]
    rw [List.filter_filter]
    have hpred : (fun (z : Incidence × Bool) =>
        match z with | (i,b) => b && p.placement.variables[i.edge.2]![axis]! == c) =
        (fun z => key z == c && z.2) := by
      funext z
      rcases z with ⟨i,b⟩
      exact Bool.and_comm _ _
    rw [hpred]
  rw [he,hp]
  exact remote_zip_weight p.incidences selection hl.symm

theorem globalUnchecked_lower (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true)
    (eta : Hints) (axis : Nat) (ha : axis < 2*p.placement.k)
    (selection : Mask) (hl : selection.length = p.incidences.length) (x : Nat → Bool) :
    Supported (Lower (2*p.placement.k) axis (weight selection))
      (globalUnchecked p eta axis selection x) := by
  unfold globalUnchecked
  have hh := lower_product (2*p.placement.k) axis ha (List.range p.placement.g)
    (fun c => uncheckedFactor p eta axis c (p.incidences.zip selection) x)
    (fun c => (remoteSlots p axis c (p.incidences.zip selection)).length)
    (fun c _ => uncheckedFactor_lower p cap hs eta axis c ha _
      (fun z hz => zip_left_mem _ _ z hz) x)
  rw [remoteSlots_partition p n m h axis ha selection hl] at hh
  exact hh

/-- Actual omitted selections have no coefficient owned by this axis. -/
theorem omitted_selection_zero (p : Prepared) (n m cap : Nat)
    (h : FiniteLocality p n m) (hs : supportOK p cap = true)
    (eta : Hints) (axis : Nat) (ha : axis < 2*p.placement.k)
    (selection : Mask) (hl : selection.length = p.incidences.length)
    (hw : cap < weight selection) (x : Nat → Bool) :
    ownedSum cap axis (globalUnchecked p eta axis selection x) = 0 := by
  have hb := globalUnchecked_lower p n m cap h hs eta axis ha selection hl x
  unfold ownedSum
  have he : (globalUnchecked p eta axis selection x).filter
      (fun (e,_) => owner cap e == some axis) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨e,c⟩ ht
    have hdeg : weight selection ≤ e[axis]! := (hb (e,c) ht).2
    have hn : owner cap e ≠ some axis := by
      intro hh
      have hc := (owner_some_spec cap e axis hh).2.1
      omega
    simp [hn]
  rw [he]
  rfl

#print axioms supported_insert
#print axioms supported_mul
#print axioms supported_product
#print axioms zip_add_degree
#print axioms zip_add_coordinate
#print axioms upper_product
#print axioms linearPart_lower
#print axioms clausePart_lower
#print axioms uncheckedFactor_lower
#print axioms remoteSlots_partition
#print axioms globalUnchecked_lower
#print axioms omitted_selection_zero

end GIR.Counting
