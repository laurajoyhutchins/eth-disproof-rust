import GirGlobalContraction

/-! Exact traversal of low-weight selections and first-axis ownership.
    The enumeration below is a proof specification, not runtime storage. -/
namespace GIR.Counting
open GIR.RobustRetrieval

def lowMasks : Nat → Nat → List Mask
  | 0,_ => [[]]
  | n+1,cap => (lowMasks n cap).map (false :: ·) ++
      if cap == 0 then [] else (lowMasks n (cap-1)).map (true :: ·)

theorem foldMasks_spec (f : Mask → β → β) (n cap : Nat) (acc : Mask) (z : β) :
    foldMasks f n cap acc z =
      (lowMasks n cap).foldl (fun a w => f (acc.reverse ++ w) a) z := by
  induction n generalizing cap acc z with
  | zero => simp [foldMasks,lowMasks]
  | succ n ih =>
    by_cases hc : cap = 0
    · subst cap
      simp [foldMasks,lowMasks,ih,List.foldl_map,List.reverse_cons,List.append_assoc]
    · simp [foldMasks,lowMasks,hc,ih,List.foldl_map,List.reverse_cons,List.append_assoc]

theorem lowMasks_mem (n cap : Nat) (w : Mask) :
    w ∈ lowMasks n cap ↔ w.length = n ∧ weight w ≤ cap := by
  induction n generalizing cap w with
  | zero => cases w <;> simp [lowMasks,weight]
  | succ n ih =>
    cases w with
    | nil => simp [lowMasks]
    | cons b w =>
      cases b <;> by_cases hc : cap = 0 <;>
        simp [lowMasks,hc,ih,weight] <;> omega

theorem lowMasks_nodup (n cap : Nat) : (lowMasks n cap).Nodup := by
  induction n generalizing cap with
  | zero => simp [lowMasks]
  | succ n ih =>
    have hm (b : Bool) (c : Nat) : ((lowMasks n c).map (b :: ·)).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp (ih c)).imp
        (fun h he => h (List.cons.inj he).2)
    by_cases hc : cap = 0
    · simpa [lowMasks,hc] using hm false cap
    · simp only [lowMasks,hc,beq_iff_eq,ite_false]
      apply List.nodup_append.mpr
      refine ⟨hm false cap,hm true (cap-1),?_⟩
      intro a ha b hb he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact Bool.noConfusion (List.cons.inj he).1

theorem lowMasks_once (n cap : Nat) (w : Mask)
    (hl : w.length = n) (hw : weight w ≤ cap) :
    (lowMasks n cap).countP (fun v => v == w) = 1 :=
  countP_single_of_nodup _ _ (lowMasks_nodup n cap) ((lowMasks_mem n cap w).mpr ⟨hl,hw⟩)

/-- The actual selection loop is an exact signed sum over the low masks. -/
theorem foldl_int_sum (xs : List α) (f : α → Int) (z : Int) :
    xs.foldl (fun a x => a + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    omega

theorem foldMasks_sum (f : Mask → Int) (n cap : Nat) (z : Int) :
    foldMasks (fun w a => a + f w) n cap [] z =
      z + ((lowMasks n cap).map f).sum := by
  rw [foldMasks_spec]
  simpa using foldl_int_sum (lowMasks n cap) f z

/-- Exact first eligible coordinate, retaining the original list index. -/
def firstLow (cap : Nat) : Exponent → Nat → Option Nat
  | [],_ => none
  | d::ds,j => if d ≤ cap then some j else firstLow cap ds (j+1)

private theorem firstLow_zip (cap : Nat) (e : Exponent) (j : Nat) :
    ((e.zipIdx j).find? (fun (d,_) => d ≤ cap)).map Prod.snd =
      firstLow cap e j := by
  induction e generalizing j with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d ≤ cap <;> simp [List.zipIdx_cons,firstLow,hd,ih]

theorem owner_firstLow (cap : Nat) (e : Exponent) :
    owner cap e = firstLow cap e 0 := firstLow_zip cap e 0

theorem firstLow_none (cap : Nat) (e : Exponent) (j : Nat) :
    firstLow cap e j = none ↔ ∀ d ∈ e, cap < d := by
  induction e generalizing j with
  | nil => simp [firstLow]
  | cons d ds ih =>
    by_cases hd : d ≤ cap <;> simp [firstLow,hd,ih,Nat.not_le] <;> omega

theorem firstLow_some (cap : Nat) (e : Exponent) (j a : Nat)
    (h : firstLow cap e j = some a) :
    j ≤ a ∧ a-j < e.length ∧ e[a-j]! ≤ cap ∧
      ∀ i < a-j, cap < e[i]! := by
  induction e generalizing j a with
  | nil => simp [firstLow] at h
  | cons d ds ih =>
    by_cases hd : d ≤ cap
    · have he : j = a := by simpa [firstLow,hd] using h
      subst a
      simp [hd]
    · have h' : firstLow cap ds (j+1) = some a := by simpa [firstLow,hd] using h
      obtain ⟨hj,hlen,hdeg,hmin⟩ := ih (j+1) a h'
      have he : a-j = (a-(j+1))+1 := by omega
      refine ⟨by omega,by simp [he]; omega,?_,?_⟩
      · simpa [he] using hdeg
      · intro i hi
        cases i with
        | zero => simpa using (Nat.lt_of_not_ge hd)
        | succ i =>
          have hi' : i < a-(j+1) := by omega
          simpa using hmin i hi'

theorem owner_some_spec (cap : Nat) (e : Exponent) (a : Nat)
    (h : owner cap e = some a) :
    a < e.length ∧ e[a]! ≤ cap ∧ ∀ i < a, cap < e[i]! := by
  rw [owner_firstLow] at h
  simpa using (firstLow_some cap e 0 a h).2

private theorem sum_lower (cap : Nat) (e : Exponent) (h : ∀ d ∈ e, cap < d) :
    e.length*(cap+1) ≤ e.sum := by
  induction e with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons,Nat.succ_mul,List.sum_cons]
    omega

/-- Average marker degree ensures some owner exists, for positive width. -/
theorem owner_exists (cap : Nat) (e : Exponent) (hpos : 0 < e.length)
    (hdeg : e.sum ≤ e.length*cap) : ∃ a, owner cap e = some a := by
  cases h : owner cap e with
  | some a => exact ⟨a,rfl⟩
  | none =>
    rw [owner_firstLow] at h
    have hl := sum_lower cap e ((firstLow_none cap e 0).mp h)
    rw [Nat.mul_add,Nat.mul_one] at hl
    omega

#print axioms foldMasks_spec
#print axioms lowMasks_mem
#print axioms lowMasks_nodup
#print axioms lowMasks_once
#print axioms foldMasks_sum
#print axioms owner_firstLow
#print axioms owner_some_spec
#print axioms owner_exists

end GIR.Counting
