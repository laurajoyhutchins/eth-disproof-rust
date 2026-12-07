import GirRobustRetrieval

/-! Construct the full address set and the paper's ordered advice table.
The keys are public and determined by the parameters; only values are advice. -/
namespace GIR.RobustRetrieval

/-- Enumerate all binary words of a given width exactly once. -/
def words : Nat → List Mask
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem mem_words (n : Nat) (s : Mask) : s ∈ words n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [words]
  | succ n ih => cases s with
    | nil => simp [words]
    | cons b s => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h he => h (List.cons.inj he).2)
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h he => h (List.cons.inj he).2)
    · intro a ha b hb he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact Bool.noConfusion (List.cons.inj he).1

/-- The source database has exactly the weight-k words of length 2k. -/
def addresses (k : Nat) : List Mask := (words (2*k)).filter (fun s => weight s == k)

theorem mem_addresses (k : Nat) (s : Mask) :
    s ∈ addresses k ↔ s.length = 2*k ∧ weight s = k := by
  simp [addresses, mem_words]

theorem addresses_nodup (k : Nat) : (addresses k).Nodup := by
  exact List.Nodup.sublist List.filter_sublist (words_nodup (2*k))

/-- The low-order masks index the transmitted advice in public order. -/
def hintKeys (n d : Nat) : List Mask := (words n).filter (fun s => weight s ≤ d)

theorem mem_hintKeys (n d : Nat) (u : Mask) :
    u ∈ hintKeys n d ↔ u.length = n ∧ weight u ≤ d := by
  simp [hintKeys, mem_words]

/-- Transmit only the integer values, not the publicly computable keys. -/
def adviceTable (k d : Nat) (value : Mask → Int) : List Int :=
  (hintKeys (2*k) d).map (hintAt (addresses k) value)

/-- Read the value matching an implicit public key. Missing/malformed input
    has a defined zero result; the exact-input theorem excludes this case. -/
def lookup : List Mask → List Int → Mask → Int
  | a :: as, v :: vs, u => if a = u then v else lookup as vs u
  | _, _, _ => 0

theorem lookup_mapped (keys : List Mask) (f : Mask → Int) (u : Mask)
    (h : u ∈ keys) : lookup keys (keys.map f) u = f u := by
  induction keys with
  | nil => simp at h
  | cons a as ih =>
    by_cases he : a = u
    · simp [lookup, he]
    · simp [lookup, he, ih (by simpa [Ne.symm he] using h)]

/-- This is the actual decoder, not a reference callback evaluating hints
    from the database. Its only private-data input is the restricted accessor. -/
def decodeTable (k d : Nat) (s : Mask) (table : List Int)
    (read : (t : Mask) → d < miss s t → Int) : Int :=
  decode (addresses k) s d (fun u _ => lookup (hintKeys (2*k) d) table u) read

theorem decodeTable_correct (k d : Nat) (s : Mask) (value : Mask → Int)
    (hs : s ∈ addresses k) (read : (t : Mask) → d < miss s t → Int)
    (hr : ∀ t h, read t h = value t) :
    decodeTable k d s (adviceTable k d value) read = value s := by
  have hsk := (mem_addresses k s).mp hs
  unfold decodeTable decode
  calc
    _ = decode (addresses k) s d (fun u _ => hintAt (addresses k) value u) read := by
      unfold decode
      apply fold_congr
      intro u hu
      split
      · apply lookup_mapped
        exact (mem_hintKeys _ _ _).mpr ⟨(subset_length u s hu).trans hsk.1, by assumption⟩
      · rfl
    _ = value s := by
      apply decode_correct _ _ _ _ (addresses_nodup k) hs
      · intro t ht
        have htk := (mem_addresses k t).mp ht
        exact ⟨hsk.1.trans htk.1.symm, hsk.2.trans htk.2.symm⟩
      · intros; rfl
      · exact hr

/-- An exact count of the transmitted scalar coordinates. -/
theorem adviceTable_length (k d : Nat) (value : Mask → Int) :
    (adviceTable k d value).length = (hintKeys (2*k) d).length := by
  simp [adviceTable]

/-- Binary databases give a value between zero and the database length at
    every transmitted coordinate. Thus fixed-width nonnegative words suffice. -/
theorem hintAt_bound (db : List Mask) (value : Mask → Int) (u : Mask)
    (hb : ∀ t ∈ db, 0 ≤ value t ∧ value t ≤ 1) :
    0 ≤ hintAt db value u ∧ hintAt db value u ≤ (db.length : Int) := by
  induction db with
  | nil => simp [hintAt]
  | cons a as ih =>
    have ha := hb a (by simp)
    have hh := ih (fun t ht => hb t (by simp [ht]))
    simp only [hintAt, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    split <;> omega

theorem adviceTable_bound (k d : Nat) (value : Mask → Int)
    (hb : ∀ t ∈ addresses k, 0 ≤ value t ∧ value t ≤ 1) :
    ∀ z ∈ adviceTable k d value, 0 ≤ z ∧ z ≤ ((addresses k).length : Int) := by
  intro z hz
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
  exact hintAt_bound _ _ _ hb

/-- Small exact fixtures include arbitrary signed values and high-order
    reads with only the opposite address available. -/
def fixtureValue (s : Mask) : Int := if s == [true,false] then 7 else -3

example : addresses 1 = [[false,true],[true,false]] := by decide
example : adviceTable 1 0 fixtureValue = [4] := by decide
example : decodeTable 1 0 [true,false] [4] (fun _ _ => -3) = 7 := by decide
example : decodeTable 1 0 [false,true] [4] (fun _ _ => 7) = -3 := by decide
example : (addresses 2).length = 6 := by decide
example : (hintKeys 4 1).length = 5 := by decide

#print axioms mem_addresses
#print axioms addresses_nodup
#print axioms decodeTable_correct
#print axioms adviceTable_length
#print axioms adviceTable_bound

end GIR.RobustRetrieval
