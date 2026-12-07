import GirRobustRetrievalTable
import QueryStreamFixedBlocks

/-! Exact bit advice for binary databases, reusing the existing verified
fixed-block codec. Budget admission is finite and explicit. -/
namespace GIR.RobustRetrieval

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace in
abbrev Blocks := QueryStreamFixedBlocks.Code

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFixedBlocks in
/-- Little-endian fixed-width encoding; values above the width truncate. -/
def encodeNat : (b : Nat) → Nat → Word b
  | 0, _ => ⟨[], rfl⟩
  | b+1, n => ⟨(decide (n%2=1)) :: (encodeNat b (n/2)).val, by
      rw [List.length_cons, (encodeNat b (n/2)).property]⟩

def readNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * readNat bs

theorem readNat_encode (b n : Nat) (hn : n < 2^b) :
    readNat (encodeNat b n).val = n := by
  induction b generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst n
    rfl
  | succ b ih =>
    have hq : n/2 < 2^b := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa [Nat.pow_succ] using hn)
    simp only [encodeNat, readNat, ih _ hq, decide_eq_true_eq]
    have hm := Nat.mod_lt n (by decide : 0 < 2)
    have he := Nat.mod_add_div n 2
    split <;> omega

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ]; omega

theorem addresses_length_bound (k : Nat) : (addresses k).length ≤ 2^(2*k) := by
  rw [← words_length]
  exact List.length_filter_le _ _

/-- A public width sufficient even for an all-ones database. -/
def packetWidth (k : Nat) : Nat := 2*k+1

/-- The number of public bits depends on parameters, not the database. -/
def packetLength (k d : Nat) : Nat := (hintKeys (2*k) d).length * packetWidth k

def adviceCode (k d : Nat) (value : Mask → Int) :
    Blocks (hintKeys (2*k) d).length (packetWidth k) :=
  fun i => encodeNat (packetWidth k)
    (hintAt (addresses k) value (hintKeys (2*k) d)[i.val]).toNat

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace in
def encodeAdvice (k d : Nat) (value : Mask → Int) : List Bool :=
  QueryStreamFixedBlocks.flat (adviceCode k d value)

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace in
def decodeAdvice (k d : Nat) (bits : List Bool) : Option (List Int) :=
  (QueryStreamFixedBlocks.decode (packetWidth k) (hintKeys (2*k) d).length bits).map
    (fun code => List.ofFn fun i => (readNat (code i).val : Int))

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace in
theorem encodeAdvice_length (k d : Nat) (value : Mask → Int) :
    (encodeAdvice k d value).length = packetLength k d :=
  QueryStreamFixedBlocks.flat_length _

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace in
theorem decodeAdvice_encode (k d : Nat) (value : Mask → Int)
    (hb : ∀ t ∈ addresses k, 0 ≤ value t ∧ value t ≤ 1) :
    decodeAdvice k d (encodeAdvice k d value) = some (adviceTable k d value) := by
  unfold decodeAdvice encodeAdvice
  rw [QueryStreamFixedBlocks.decode_flat]
  simp only [Option.map_some, Option.some.injEq]
  apply List.ext_getElem
  · simp [adviceTable]
  · intro i hi hj
    simp only [List.getElem_ofFn, adviceTable, List.getElem_map]
    let key := (hintKeys (2*k) d)[i]'(by simpa using hi)
    let v := hintAt (addresses k) value key
    change (readNat (encodeNat (packetWidth k) v.toNat).val : Int) = v
    have hv := hintAt_bound (addresses k) value key hb
    have hnat := Int.toNat_le.mpr hv.2
    have hlen := addresses_length_bound k
    have hpos := Nat.two_pow_pos (2*k)
    have hlt : v.toNat < 2^(packetWidth k) := by
      unfold packetWidth; rw [Nat.pow_succ]; omega
    rw [readNat_encode _ _ hlt, Int.toNat_of_nonneg hv.1]

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace in
theorem decodeAdvice_none_iff (k d : Nat) (bits : List Bool) :
    decodeAdvice k d bits = none ↔ bits.length ≠ packetLength k d := by
  unfold decodeAdvice packetLength
  rw [Option.map_eq_none_iff, QueryStreamFixedBlocks.decode_none_iff]

def decodePacket (k d : Nat) (s : Mask) (bits : List Bool)
    (read : (t : Mask) → d < miss s t → Int) : Option Int :=
  (decodeAdvice k d bits).map (fun table => decodeTable k d s table read)

theorem decodePacket_correct (k d : Nat) (s : Mask) (value : Mask → Int)
    (hs : s ∈ addresses k) (hb : ∀ t ∈ addresses k, 0 ≤ value t ∧ value t ≤ 1)
    (read : (t : Mask) → d < miss s t → Int) (hr : ∀ t h, read t h = value t) :
    decodePacket k d s (encodeAdvice k d value) read = some (value s) := by
  rw [decodePacket, decodeAdvice_encode k d value hb, Option.map_some,
    decodeTable_correct k d s value hs read hr]

/-- The rational admission check uses integer arithmetic, not floating point.
    delta is p/q. The inequality is the exact fixed-width advice budget. -/
def budgetOK (k d p q : Nat) : Bool :=
  decide (0 < k ∧ 0 < p ∧ 2*p < q ∧ d < k ∧
    q * packetLength k d ≤ p * (addresses k).length ∧ (q-p)*k ≤ q*(d+1))

theorem budgetOK_spec (k d p q : Nat) (h : budgetOK k d p q = true) :
    q * packetLength k d ≤ p * (addresses k).length ∧ (q-p)*k ≤ q*(d+1) :=
  (of_decide_eq_true h).2.2.2.2

/-- For an admitted parameter choice, every read is far in the paper's
    rational Hamming metric (distance >= (1-delta) * 2k). -/
theorem budget_far (k d p q : Nat) (h : budgetOK k d p q = true)
    (s t : Mask) (hs : s ∈ addresses k) (ht : t ∈ addresses k)
    (hr : d < miss s t) : (q-p)*(2*k) ≤ q*hamming s t := by
  have hsk := (mem_addresses k s).mp hs
  have htk := (mem_addresses k t).mp ht
  have hl := hsk.1.trans htk.1.symm
  have hw := weight_miss s t hl
  have hd := distance_eq s t hl
  have hdist : 2*(d+1) ≤ hamming s t := by omega
  have h1 := Nat.mul_le_mul_right 2 (budgetOK_spec k d p q h).2
  have h2 := Nat.mul_le_mul_left q hdist
  calc
    (q-p)*(2*k) = ((q-p)*k)*2 := by rw [Nat.mul_comm 2 k, Nat.mul_assoc]
    _ ≤ (q*(d+1))*2 := h1
    _ = q*(2*(d+1)) := by rw [Nat.mul_assoc, Nat.mul_comm (d+1) 2]
    _ ≤ q*hamming s t := h2

def bitFixture (s : Mask) : Int := if s == [true,false] then 1 else 0
example : encodeAdvice 1 0 bitFixture = [true,false,false] := by decide
example : decodePacket 1 0 [true,false] [true,false,false] (fun _ _ => 0) = some 1 := by decide
example : decodePacket 1 0 [true,false] [true,false] (fun _ _ => 0) = none := by decide
example : decodePacket 1 0 [true,false] [true,false,false,true] (fun _ _ => 0) = none := by decide

#print axioms readNat_encode
#print axioms encodeAdvice_length
#print axioms decodeAdvice_encode
#print axioms decodeAdvice_none_iff
#print axioms decodePacket_correct
#print axioms budgetOK_spec
#print axioms budget_far

end GIR.RobustRetrieval
