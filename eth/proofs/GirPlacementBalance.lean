import GirEmbedding

/-! Balance facts for the exact cyclic placement used by place. -/
namespace GIR.Embedding

theorem digits_length (g u j : Nat) : (digits g u j).length = u := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih => simp [digits, ih]

theorem digits_bounded (g u j : Nat) (hg : 0 < g) :
    ∀ a ∈ digits g u j, a < g := by
  induction u generalizing j with
  | zero => simp [digits]
  | succ u ih =>
    intro a ha
    simp only [digits, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Nat.mod_lt _ hg
    · exact ih _ _ ha

theorem digits_get (g u j a : Nat) (ha : a < u) :
    (digits g u j)[a]! = (j/g^a)%g := by
  induction u generalizing j a with
  | zero => omega
  | succ u ih =>
    cases a with
    | zero => simp [digits]
    | succ a =>
      rw [digits, List.getElem!_cons_succ, ih _ _ (by omega), Nat.div_div_eq_div_mul,
        Nat.pow_succ, Nat.mul_comm g (g^a)]

theorem count_interval (n l h : Nat) (hl : l ≤ h) :
    (List.range n).countP (fun j => decide (l ≤ j ∧ j < h)) = min n h - min n l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add, decide_eq_true_eq]
    split <;> omega

theorem count_period (p : Nat → Bool) (K n : Nat) (hK : 0 < K)
    (hp : ∀ j, p (K+j) = p j) :
    (List.range n).countP p ≤ (n/K)*(List.range K).countP p + K := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < K
    · rw [Nat.div_eq_of_lt hn, Nat.zero_mul, Nat.zero_add]
      exact Nat.le_trans List.countP_le_length (by simpa using Nat.le_of_lt hn)
    · have hn' : K ≤ n := by omega
      have he : n = K+(n-K) := by omega
      have hdiv : n/K = (n-K)/K+1 := by
        calc
          n/K = ((n-K)+K*1)/K := by congr 1; omega
          _ = (n-K)/K+1 := Nat.add_mul_div_left _ _ hK
      have hcount : (List.range n).countP p = (List.range K).countP p +
          (List.range (n-K)).countP (p ∘ (K+·)) := by
        exact (congrArg (List.countP p) (congrArg List.range he)).trans (by
          rw [List.range_add, List.countP_append, List.countP_map])
      have hm : (List.range (n-K)).countP (p ∘ (K+·)) =
          (List.range (n-K)).countP p := by
        apply List.countP_congr
        intro j _
        exact Iff.of_eq (congrArg (· = true) (hp j))
      rw [hcount,hm,hdiv,Nat.add_mul,Nat.one_mul]
      have hh := ih (n-K) (by omega)
      omega


theorem vertexColor_get (g u j a : Nat) (ha : a < u) :
    (vertexColor g u j)[a]! = (j/g^a)%g := by
  rw [vertexColor, digits_get _ _ _ _ ha, ← Nat.mod_mul_right_div_self,
    ← Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow g (by omega)),
    Nat.pow_succ, Nat.mod_mul_right_div_self]

theorem coordinate_period_count (g a c : Nat) (hg : 0 < g) (hc : c < g) :
    (List.range (g^(a+1))).countP (fun j => (j/g^a)%g == c) = g^a := by
  have hA : 0 < g^a := Nat.pow_pos hg
  have hlim : (c+1)*g^a ≤ g^(a+1) := by
    rw [Nat.pow_succ, Nat.mul_comm (g^a) g]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : (List.range (g^(a+1))).countP (fun j => (j/g^a)%g == c) =
      (List.range (g^(a+1))).countP (fun j => decide (c*g^a ≤ j ∧ j < (c+1)*g^a)) := by
    apply List.countP_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    have hq : j/g^a < g := (Nat.div_lt_iff_lt_mul hA).mpr (by
      simpa [Nat.pow_succ, Nat.mul_comm] using hj')
    rw [Nat.mod_eq_of_lt hq]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨(Nat.le_div_iff_mul_le hA).mp (by omega),
        (Nat.div_lt_iff_lt_mul hA).mp (by omega)⟩
    · intro h
      have h1 := (Nat.le_div_iff_mul_le hA).mpr h.1
      have h2 := (Nat.div_lt_iff_lt_mul hA).mpr h.2
      omega
  rw [he, count_interval _ _ _ (Nat.mul_le_mul_right _ (by omega)),
    Nat.min_eq_right hlim, Nat.min_eq_right (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hlim),
    Nat.add_mul, Nat.one_mul]
  omega

theorem variable_cluster_bound (g u n a c : Nat) (hg : 0 < g) (ha : a < u) (hc : c < g) :
    ((List.range n).map (vertexColor g u)).countP (fun x => x[a]! == c) ≤ n/g+g^u := by
  let K := g^(a+1)
  let p := fun j => (j/g^a)%g == c
  have hK : 0 < K := Nat.pow_pos hg
  have he : ((List.range n).map (vertexColor g u)).countP (fun x => x[a]! == c) =
      (List.range n).countP p := by
    rw [List.countP_map]
    apply List.countP_congr
    intro j _
    change ((vertexColor g u j)[a]! == c) = true ↔ p j = true
    rw [vertexColor_get _ _ _ _ ha]
  have hp : ∀ j, p (K+j) = p j := by
    intro j
    dsimp [p,K]
    rw [Nat.pow_succ, Nat.mul_comm (g^a) g, Nat.mul_comm g (g^a), Nat.add_comm,
      Nat.add_mul_div_left _ _ (Nat.pow_pos hg), Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_mod]
  have hcount := count_period p K n hK hp
  rw [coordinate_period_count g a c hg hc] at hcount
  have hmul : (n/K)*g^a ≤ n/g := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    rw [Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.div_mul_le_self _ _
  have hpow : K ≤ g^u := Nat.pow_le_pow_right hg (by omega)
  rw [he]
  omega

#print axioms digits_length
#print axioms digits_bounded
#print axioms vertexColor_get
#print axioms coordinate_period_count
#print axioms variable_cluster_bound


private theorem snoc_induction {P : List α → Prop} (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs++[x])) (xs : List α) : P xs := by
  have h (ys : List α) : P ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using h xs.reverse

/-- Prefix ranks within any selected type form precisely a consecutive range.
    This uses the same zipIdx/take/countP construction as predColors. -/
theorem count_rank (xs : List α) (p : α → Bool) (f : Nat → Bool) :
    xs.zipIdx.countP (fun z => p z.1 && f ((xs.take z.2).countP p)) =
      (List.range (xs.countP p)).countP f := by
  induction xs using snoc_induction with
  | nil => rfl
  | snoc xs x ih =>
    rw [List.zipIdx_append, List.countP_append]
    have he : xs.zipIdx.countP (fun z => p z.1 && f (((xs++[x]).take z.2).countP p)) =
        xs.zipIdx.countP (fun z => p z.1 && f ((xs.take z.2).countP p)) := by
      apply List.countP_congr
      intro z hz
      have h := List.mem_zipIdx hz
      simp only [Nat.zero_add] at h
      rw [List.take_append_of_le_length (by omega : z.2 ≤ xs.length)]
    rw [he,ih,List.countP_append]
    simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      List.countP_cons, List.countP_nil]
    cases p x <;> simp [List.range_succ,List.countP_append]

/-- The actual typed-reader rank is independent of the other reader types. -/
theorem pred_type_count (g u : Nat) (rows : List (List Nat)) (T : List Address)
    (f : Address → Bool) :
    rows.zipIdx.countP (fun z => predType g u z.1 == T &&
      f (vertexColor g u ((rows.take z.2).countP
        (fun r => predType g u r == predType g u z.1)))) =
      (List.range (rows.countP (fun r => predType g u r == T))).countP
        (fun j => f (vertexColor g u j)) := by
  rw [← count_rank rows (fun r => predType g u r == T) (fun j => f (vertexColor g u j))]
  apply List.countP_congr
  intro z _
  by_cases h : predType g u z.1 = T <;> simp [h]

#print axioms count_rank
#print axioms pred_type_count


/-- Sharper period bound for the count of a whole address within a type. -/
theorem count_period_ceil (p : Nat → Bool) (K n : Nat) (hK : 0 < K)
    (hp : ∀ j, p (K+j) = p j) :
    (List.range n).countP p ≤ (n/K+1)*(List.range K).countP p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < K
    · rw [Nat.div_eq_of_lt hn, Nat.zero_add, Nat.one_mul]
      have h : K = n+(K-n) := by omega
      have he := congrArg (List.countP p) (congrArg List.range h)
      rw [List.range_add, List.countP_append] at he
      omega
    · have he : n = K+(n-K) := by omega
      have hdiv : n/K = (n-K)/K+1 := by
        calc
          n/K = ((n-K)+K*1)/K := by congr 1; omega
          _ = (n-K)/K+1 := Nat.add_mul_div_left _ _ hK
      have hcount : (List.range n).countP p = (List.range K).countP p +
          (List.range (n-K)).countP (p ∘ (K+·)) := by
        exact (congrArg (List.countP p) (congrArg List.range he)).trans (by
          rw [List.range_add, List.countP_append, List.countP_map])
      have hm : (List.range (n-K)).countP (p ∘ (K+·)) =
          (List.range (n-K)).countP p := by
        apply List.countP_congr
        intro j _
        exact Iff.of_eq (congrArg (· = true) (hp j))
      rw [hcount,hm,hdiv,Nat.add_mul,Nat.one_mul]
      have hh := ih (n-K) (by omega)
      omega

theorem digits_injective (g u i j : Nat) (hg : 0 < g) (hi : i < g^u) (hj : j < g^u)
    (h : digits g u i = digits g u j) : i = j := by
  induction u generalizing i j with
  | zero => simp at hi hj; omega
  | succ u ih =>
    simp only [digits,List.cons.injEq] at h
    have hi' : i/g < g^u := (Nat.div_lt_iff_lt_mul hg).mpr (by
      simpa [Nat.pow_succ] using hi)
    have hj' : j/g < g^u := (Nat.div_lt_iff_lt_mul hg).mpr (by
      simpa [Nat.pow_succ] using hj)
    exact Nat.ext_div_mod (ih _ _ hi' hj' h.2) h.1

theorem count_unique_range (p : Nat → Bool) (n : Nat)
    (h : ∀ i j, i < n → j < n → p i = true → p j = true → i = j) :
    (List.range n).countP p ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    simp only [List.countP_cons,List.countP_nil,Nat.zero_add]
    split
    · rename_i hp
      have hz : (List.range n).countP p = 0 := List.countP_eq_zero.mpr (by
        intro i hi hpi
        have hn := List.mem_range.mp hi
        have he := h i n (by omega) (by omega) hpi hp
        omega)
      omega
    · have hh := ih (fun i j hi hj => h i j (by omega) (by omega))
      omega

theorem fullAddress_count_bound (g u n : Nat) (w : Address) (hg : 0 < g) :
    (List.range n).countP (fun j => vertexColor g u j == w) ≤ n/(g^u)+1 := by
  let K := g^u
  let p := fun j => vertexColor g u j == w
  have hK : 0 < K := Nat.pow_pos hg
  have hp : ∀ j, p (K+j) = p j := by
    intro j
    dsimp [p,vertexColor,K]
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  have hb := count_period_ceil p K n hK hp
  have ho : (List.range K).countP p ≤ 1 := by
    apply count_unique_range
    intro i j hi hj hpi hpj
    have he : vertexColor g u i = vertexColor g u j :=
      (beq_iff_eq.mp hpi).trans (beq_iff_eq.mp hpj).symm
    unfold vertexColor at he
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
    exact digits_injective g u i j hg hi hj he
  exact Nat.le_trans hb (by simpa using Nat.mul_le_mul_left (n/K+1) ho)

/-- Each reader type is assigned to every full address at most
    floor(type population / g^u)+1 times by the existing predColors rank. -/
theorem pred_type_address_bound (g u : Nat) (rows : List (List Nat))
    (T : List Address) (w : Address) (hg : 0 < g) :
    rows.zipIdx.countP (fun z => predType g u z.1 == T &&
      vertexColor g u ((rows.take z.2).countP
        (fun r => predType g u r == predType g u z.1)) == w) ≤
      (rows.countP (fun r => predType g u r == T))/(g^u)+1 := by
  rw [pred_type_count g u rows T (fun a => a == w)]
  exact fullAddress_count_bound g u _ w hg

#print axioms count_period_ceil
#print axioms digits_injective
#print axioms fullAddress_count_bound
#print axioms pred_type_address_bound


/-- Exactly the cluster-cap conjunct of placementOK. -/
theorem place_cluster_bound (g k n : Nat) (rows : List (List Nat)) (hg : 0 < g) :
    (List.range (2*k)).all (fun a => (List.range g).all fun c =>
      (place g k n rows).variables.countP (fun x => x[a]! == c) ≤ n/g+g^(2*k)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro c hc
  exact decide_eq_true (variable_cluster_bound g (2*k) n a c hg
    (List.mem_range.mp ha) (List.mem_range.mp hc))

/-- Scaled type-load estimate, in the form used by incidence balance. -/
theorem pred_type_scaled_bound (g u : Nat) (rows : List (List Nat))
    (T : List Address) (w : Address) (hg : 0 < g) :
    g^u * rows.zipIdx.countP (fun z => predType g u z.1 == T &&
      vertexColor g u ((rows.take z.2).countP
        (fun r => predType g u r == predType g u z.1)) == w) ≤
      rows.countP (fun r => predType g u r == T) + g^u := by
  have h := Nat.mul_le_mul_left (g^u) (pred_type_address_bound g u rows T w hg)
  rw [Nat.mul_add,Nat.mul_one] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_div_le _ _) _)

example : ((List.range 17).map (vertexColor 2 3)).countP (fun x => x[2]! == 0) = 9 := by decide
example : ([0,1,0,0,1,0] : List Nat).zipIdx.countP (fun z => z.1 == 0 &&
    (([0,1,0,0,1,0] : List Nat).take z.2).countP (· == 0) % 2 == 0) = 2 := by decide

#eval predColors 2 2 [[0,1],[1,0],[2],[0,1],[1,0],[1,0]]

#print axioms place_cluster_bound
#print axioms pred_type_scaled_bound

end GIR.Embedding
