import GirAdviceContract

/-! Fixed-width serialization of the actual occupied advice vectors. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

/-- Encode the actual values, not the unused database slots. -/
def encodeHint (k : Nat) (vs : List Int) : Mask :=
  QueryStreamFixedBlocks.flat (fun i : Fin vs.length =>
    encodeNat (packetWidth k) vs[i.val].toNat)

def decodeHint (k len : Nat) (bits : Mask) : Option (List Int) :=
  (QueryStreamFixedBlocks.decode (packetWidth k) len bits).map
    (fun code => List.ofFn fun i => (readNat (code i).val : Int))

theorem encodeHint_length (k : Nat) (vs : List Int) :
    (encodeHint k vs).length = vs.length * packetWidth k :=
  QueryStreamFixedBlocks.flat_length _

theorem decodeHint_roundtrip (k : Nat) (vs : List Int)
    (hb : ∀ v ∈ vs, 0 ≤ v ∧ v.toNat < 2^(packetWidth k)) :
    decodeHint k vs.length (encodeHint k vs) = some vs := by
  unfold decodeHint encodeHint
  rw [QueryStreamFixedBlocks.decode_flat]
  simp only [Option.map_some,Option.some.injEq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn]
    change (readNat (encodeNat (packetWidth k) (vs[i]'hj).toNat).val : Int) = vs[i]
    have hv := hb _ (List.getElem_mem hj)
    rw [readNat_encode _ _ hv.2,Int.toNat_of_nonneg hv.1]

theorem decodeHint_reject_length (k len : Nat) (bits : Mask) :
    decodeHint k len bits = none ↔ bits.length ≠ len * packetWidth k := by
  unfold decodeHint
  rw [Option.map_eq_none_iff,QueryStreamFixedBlocks.decode_none_iff]

theorem encodeHint_injective (k : Nat) (a b : List Int)
    (ha : ∀ v ∈ a, 0 ≤ v ∧ v.toNat < 2^(packetWidth k))
    (hb : ∀ v ∈ b, 0 ≤ v ∧ v.toNat < 2^(packetWidth k))
    (hl : a.length = b.length) (he : encodeHint k a = encodeHint k b) : a = b := by
  have h1 := decodeHint_roundtrip k a ha
  have h2 := decodeHint_roundtrip k b hb
  rw [hl,he,h2] at h1
  exact (Option.some.inj h1).symm

/-- Every actual hint fits the public word width whenever the occupied
    copy is no larger than the public address space. -/
theorem hintVector_bounded (k : Nat) (keys : List Mask) (b : List Slot)
    (x : Nat → Bool) (hcap : b.length ≤ 2^(2*k)) :
    ∀ v ∈ hintVector keys b x (fun _ => true), 0 ≤ v ∧ v.toNat < 2^(packetWidth k) := by
  intro v hv
  unfold hintVector at hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  let m := (b.filter fun s => true && disjoint u s.mask && x s.edge.2).length
  change 0 ≤ (m : Int) ∧ (Int.ofNat m).toNat < 2^(packetWidth k)
  have hm : m ≤ b.length := List.length_filter_le _ _
  have hlt : m < 2^(packetWidth k) := by
    unfold packetWidth
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos (2*k)
    omega
  exact ⟨by omega,by simpa using hlt⟩

/-- Each transmitted block has the actual public length and roundtrips. -/
theorem preparedAdvice_codec (p : Prepared) (x : Nat → Bool)
    (hcap : ∀ b ∈ p.blocks, b.length ≤ 2^(2*p.placement.k)) :
    ∀ v ∈ preparedAdvice p x,
      (encodeHint p.placement.k v).length = p.keys.length * packetWidth p.placement.k ∧
      decodeHint p.placement.k p.keys.length (encodeHint p.placement.k v) = some v := by
  intro v hv
  unfold preparedAdvice at hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  have hl : (hintVector p.keys b x (fun _ => true)).length = p.keys.length := by
    simp [hintVector]
  constructor
  · rw [encodeHint_length,hl]
  · rw [← hl]
    exact decodeHint_roundtrip _ _ (hintVector_bounded _ _ _ _ (hcap b hb))

theorem place_preparedAdvice_codec (g k n d : Nat) (f : Formula) (hg : 0 < g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) (x : Nat → Bool) :
    let p := prepare (place g k n (f.map (List.map Prod.fst))) d f
    ∀ v ∈ preparedAdvice p x,
      (encodeHint k v).length = p.keys.length * packetWidth k ∧
      decodeHint k p.keys.length (encodeHint k v) = some v := by
  let rows := f.map (List.map Prod.fst)
  let p := prepare (place g k n rows) d f
  change ∀ v ∈ preparedAdvice p x,
    (encodeHint p.placement.k v).length = p.keys.length * packetWidth p.placement.k ∧
    decodeHint p.placement.k p.keys.length (encodeHint p.placement.k v) = some v
  apply preparedAdvice_codec
  intro b hb
  change b ∈ copies (place g k n rows) at hb
  have hc := place_copy_capacity g k n rows hg hv b hb
  rw [databaseSizeRun_eq] at hc
  exact Nat.le_trans hc (addresses_length_bound k)

def encodePreparedAdvice (p : Prepared) (x : Nat → Bool) : Mask :=
  (preparedAdvice p x).flatMap (encodeHint p.placement.k)

private theorem encode_blocks_length (k : Nat) (bs : List (List Slot))
    (keys : List Mask) (x : Nat → Bool) :
    ((bs.map fun b => hintVector keys b x (fun _ => true)).flatMap (encodeHint k)).length =
      bs.length * (keys.length * packetWidth k) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,encodeHint_length,
      hintVector,List.length_map,List.length_cons,Nat.succ_mul]
    change keys.length * packetWidth k +
      ((bs.map fun b => hintVector keys b x (fun _ => true)).flatMap (encodeHint k)).length =
        bs.length * (keys.length * packetWidth k) + keys.length * packetWidth k
    rw [ih,Nat.add_comm]

theorem encodePreparedAdvice_length (p : Prepared) (x : Nat → Bool) :
    (encodePreparedAdvice p x).length =
      p.blocks.length * (p.keys.length * packetWidth p.placement.k) :=
  encode_blocks_length _ _ _ _

/-- The earlier padding theorem bounds the actual serialized payload. -/
theorem place_advice_packet_budget (a b g k n d : Nat) (f : Formula)
    (x : Nat → Bool)
    (h : globalBudgetOK n d a b (place g k n (f.map (List.map Prod.fst))) = true) :
    b * (encodePreparedAdvice (prepare (place g k n (f.map (List.map Prod.fst))) d f) x).length
      ≤ a*n := by
  rw [encodePreparedAdvice_length]
  exact globalBudget_bound n d a b (place g k n (f.map (List.map Prod.fst))) h

theorem direct_packet_zero (g k n : Nat) (f : Formula) (x : Nat → Bool) :
    encodePreparedAdvice (directPrepared g k n f) x = [] := by
  rw [encodePreparedAdvice,direct_advice_actual]
  rfl

theorem direct_advice_codec (g k n : Nat) (f : Formula) (x : Nat → Bool) :
    ∀ v ∈ preparedAdvice (directPrepared g k n f) x,
      decodeHint k 0 (encodeHint k v) = some v := by
  intro v hv
  rw [direct_advice_actual] at hv
  have he : v = [] := by simpa using hv
  subst v
  exact decodeHint_roundtrip _ _ (by intro v hv; cases hv)

example : decodeHint 1 2 (encodeHint 1 [0,4]) = some [0,4] := by decide
example : decodeHint 1 2 [true,false,false] = none := by decide
example : decodeHint 1 0 [] = some [] := by decide

#print axioms decodeHint_roundtrip
#print axioms decodeHint_reject_length
#print axioms encodeHint_injective
#print axioms hintVector_bounded
#print axioms place_preparedAdvice_codec
#print axioms encodePreparedAdvice_length
#print axioms place_advice_packet_budget
#print axioms direct_packet_zero
#print axioms direct_advice_codec

end GIR.Counting
