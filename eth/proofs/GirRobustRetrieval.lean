import Lean

/-! Executable robust retrieval, Mazor--Pass, ECCC TR26-347, Theorem 8.
The integer-linear decoder is restricted to advice and distant data reads.
The asymptotic advice-budget existence proof is a separate obligation. -/
namespace GIR.RobustRetrieval

abbrev Mask := List Bool

def weight : Mask → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + weight bs

def miss : Mask → Mask → Nat
  | a :: as, b :: bs => (if a && !b then 1 else 0) + miss as bs
  | _, _ => 0

def hamming : Mask → Mask → Nat
  | a :: as, b :: bs => (if a != b then 1 else 0) + hamming as bs
  | _, _ => 0

def subset : Mask → Mask → Bool
  | a :: as, b :: bs => (!a || b) && subset as bs
  | [], [] => true
  | _, _ => false

def disjoint : Mask → Mask → Bool
  | a :: as, b :: bs => !(a && b) && disjoint as bs
  | [], [] => true
  | _, _ => false

/-- A recursive signed subset fold: false selects no bit, true selects
    both branches with opposite signs. No list of subsets is materialized. -/
def signedFold : Mask → (Mask → Int) → Int
  | [], f => f []
  | false :: s, f => signedFold s (fun u => f (false :: u))
  | true :: s, f => signedFold s (fun u => f (false :: u)) -
      signedFold s (fun u => f (true :: u))

theorem fold_congr (s : Mask) (f g : Mask → Int)
    (h : ∀ u, subset u s = true → f u = g u) : signedFold s f = signedFold s g := by
  induction s generalizing f g with
  | nil => exact h [] rfl
  | cons b s ih =>
    cases b <;> simp only [signedFold]
    · apply ih; intro u hu; exact h (false :: u) (by simpa [subset] using hu)
    · rw [ih (fun u => f (false :: u)) (fun u => g (false :: u))
        (fun u hu => h _ (by simpa [subset] using hu))]
      rw [ih (fun u => f (true :: u)) (fun u => g (true :: u))
        (fun u hu => h _ (by simpa [subset] using hu))]

theorem fold_zero (s : Mask) : signedFold s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [signedFold, ih]

theorem fold_add (s : Mask) (f g : Mask → Int) :
    signedFold s (fun u => f u + g u) = signedFold s f + signedFold s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons b s ih => cases b <;> simp only [signedFold, ih] <;> omega

theorem fold_sum (s : Mask) (ts : List α) (f : Mask → α → Int) :
    signedFold s (fun u => (ts.map (f u)).sum) =
      (ts.map (fun t => signedFold s (fun u => f u t))).sum := by
  induction ts with
  | nil => exact fold_zero s
  | cons t ts ih => simp only [List.map_cons, List.sum_cons]; rw [fold_add, ih]

/-- Inclusion-exclusion cancels every address not containing S. -/
theorem cancellation (s t : Mask) (h : s.length = t.length) (z : Int) :
    signedFold s (fun u => if disjoint u t then z else 0) =
      if subset s t then z else 0 := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [signedFold, subset, disjoint]
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have hl : s.length = t.length := by simpa using h
      cases a <;> cases b <;> simp only [signedFold, disjoint, subset, Bool.false_and,
        Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_false]
      · exact ih t hl
      · exact ih t hl
      · omega
      · rw [fold_zero, ih t hl]; omega

theorem subset_length (s t : Mask) (h : subset s t = true) : s.length = t.length := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [subset]
  | cons a s ih =>
    cases t with
    | nil => simp [subset] at h
    | cons b t =>
      have ht : subset s t = true := (Bool.and_eq_true_iff.mp h).2
      simp [ih t ht]

theorem subset_weight (s t : Mask) (h : subset s t = true) : weight s ≤ weight t := by
  induction s generalizing t with
  | nil => simp [weight]
  | cons a s ih =>
    cases t with
    | nil => simp [subset] at h
    | cons b t =>
      have ht := ih t (Bool.and_eq_true_iff.mp h).2
      cases a <;> cases b <;> simp [subset] at h <;> simp [weight] at * <;> omega

theorem subset_eq (s t : Mask) (h : subset s t = true) (hw : weight s = weight t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [subset]
  | cons a s ih =>
    cases t with
    | nil => simp [subset] at h
    | cons b t =>
      have hs : subset s t = true := (Bool.and_eq_true_iff.mp h).2
      have hwle := subset_weight s t hs
      cases a <;> cases b <;> simp [subset] at h <;> simp [weight] at * <;> try omega
      all_goals exact ih t hs hw

theorem subset_self (s : Mask) : subset s s = true := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [subset, ih]

/-- Every high-order hint term needs only positions missing at least all
    selected bits of its mask. -/
theorem locality (u s t : Mask) (hs : subset u s = true) (ht : disjoint u t = true) :
    weight u ≤ miss s t := by
  induction u generalizing s t with
  | nil => simp [weight]
  | cons a u ih =>
    cases s with
    | nil => simp [subset] at hs
    | cons b s =>
      cases t with
      | nil => simp [disjoint] at ht
      | cons c t =>
        have h := ih s t (Bool.and_eq_true_iff.mp hs).2 (Bool.and_eq_true_iff.mp ht).2
        cases a <;> cases b <;> cases c <;> simp [subset] at hs <;>
          simp [disjoint] at ht <;> simp [weight, miss] at * <;> omega

theorem weight_miss (s t : Mask) (hl : s.length = t.length) :
    weight s + miss t s = weight t + miss s t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [weight, miss]
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have h := ih t (by simpa using hl)
      cases a <;> cases b <;> simp [weight, miss] <;> omega

theorem distance_eq (s t : Mask) (hl : s.length = t.length) :
    hamming s t = miss s t + miss t s := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [hamming, miss]
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have h := ih t (by simpa using hl)
      cases a <;> cases b <;> simp [hamming, miss] <;> omega

theorem locality_distance (u s t : Mask) (d : Nat) (hs : subset u s = true)
    (ht : disjoint u t = true) (hl : s.length = t.length) (hw : weight s = weight t)
    (hd : d < weight u) : 2 * (d+1) ≤ hamming s t := by
  have h := locality u s t hs ht
  have h₁ := weight_miss s t hl
  have h₂ := distance_eq s t hl
  omega

/-- The untruncated source hint at one mask. -/
def hintAt (db : List Mask) (value : Mask → Int) (u : Mask) : Int :=
  (db.map fun t => if disjoint u t then value t else 0).sum

/-- Read only addresses meeting the directed distance cutoff. The caller
    supplies the public advice separately from the restricted data accessor. -/
def farHint (db : List Mask) (s : Mask) (d : Nat)
    (read : (t : Mask) → d < miss s t → Int) (u : Mask) : Int :=
  (db.map fun t => if disjoint u t then
    if h : d < miss s t then read t h else 0 else 0).sum

def decode (db : List Mask) (s : Mask) (d : Nat)
    (advice : (u : Mask) → weight u ≤ d → Int)
    (read : (t : Mask) → d < miss s t → Int) : Int :=
  signedFold s fun u => if h : weight u ≤ d then advice u h else farHint db s d read u

theorem farHint_eq (db : List Mask) (s u : Mask) (d : Nat)
    (value : Mask → Int) (read : (t : Mask) → d < miss s t → Int)
    (hr : ∀ t h, read t h = value t) (hs : subset u s = true) (hd : d < weight u) :
    farHint db s d read u = hintAt db value u := by
  unfold farHint hintAt
  congr 1
  apply List.map_congr_left
  intro t _
  split
  · have hh : d < miss s t := Nat.lt_of_lt_of_le hd (locality u s t hs (by assumption))
    simp [hh, hr]
  · rfl

theorem sum_unique (db : List Mask) (s : Mask) (value : Mask → Int)
    (hn : db.Nodup) (hm : s ∈ db) :
    (db.map fun t => if s = t then value t else 0).sum = value s := by
  induction db with
  | nil => simp at hm
  | cons t db ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases he : s = t
    · subst t
      have hz : (db.map fun t => if s = t then value t else 0).sum = 0 := by
        have hmap : (db.map fun t => if s = t then value t else 0) = db.map (fun _ => 0) := by
          apply List.map_congr_left
          intro t ht
          have hne : s ≠ t := fun he => hn'.1 (he ▸ ht)
          simp [hne]
        rw [hmap]
        induction db with
        | nil => rfl
        | cons a l ih' => simp_all
      simp [hz]
    · have hm' : s ∈ db := by simpa [he] using hm
      simp [he, ih hn'.2 hm']

/-- Exact recovery for any duplicate-free database of equal-weight words.
    No access to values at near addresses occurs in decode. -/
theorem decode_correct (db : List Mask) (s : Mask) (d : Nat)
    (value : Mask → Int) (hn : db.Nodup) (hm : s ∈ db)
    (hw : ∀ t ∈ db, s.length = t.length ∧ weight s = weight t)
    (advice : (u : Mask) → weight u ≤ d → Int)
    (read : (t : Mask) → d < miss s t → Int)
    (ha : ∀ u h, advice u h = hintAt db value u)
    (hr : ∀ t h, read t h = value t) : decode db s d advice read = value s := by
  unfold decode
  calc
    _ = signedFold s (hintAt db value) := by
      apply fold_congr; intro u hu; split
      · exact ha _ _
      · exact farHint_eq db s u d value read hr hu (by omega)
    _ = (db.map (fun t => signedFold s (fun u => if disjoint u t then value t else 0))).sum :=
      fold_sum s db (fun u t => if disjoint u t then value t else 0)
    _ = (db.map fun t => if s = t then value t else 0).sum := by
      congr 1; apply List.map_congr_left; intro t ht
      rw [cancellation s t (hw t ht).1]
      by_cases he : s = t
      · subst t; simp [subset_self]
      · have hn' : subset s t ≠ true := fun h => he (subset_eq s t h (hw t ht).2)
        simp [he, hn']
    _ = value s := sum_unique db s value hn hm

#print axioms cancellation
#print axioms locality_distance
#print axioms decode_correct

end GIR.RobustRetrieval
