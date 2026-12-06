import QueryStreamFixedBlocks
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramPreparedFactorFields
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgramPreparedCacheCanonical

/-! Remove two proof-side witness choices from the data path: the fixed
width idempotent array is decoded from its actual output port, and the H
cache is constructed by the original row iteration, padded to the declared
width. Classical witnesses occur only in equality proofs. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamProducedBytes

open SqrtLog SubexpLiftRing SubexpQuarticRing
open LeafParametersProgram LeafProgram.PreparedSource
open LeafHeadSetupProgram
open scoped BigOperators

/-- Interpret exactly the actual coefficient-major port281. No modulus,
    cache or inverse witness is recovered by choice. -/
def idempotentRun (t : ℕ) (e : LeafRingSetupProgram.Data) :
    Option (RingProgram.Code (RingProgram.ScalarCode 3 t) (3*t)) :=
  QueryStreamFixedBlocks.decode (baseWidth 3 t) (3*t) (e.stacks 281)

theorem idempotentRun_flat (t : ℕ) (e : LeafRingSetupProgram.Data)
    (code : RingProgram.Code (RingProgram.ScalarCode 3 t) (3*t))
    (h : e.stacks 281 = RingProgram.flat code) :
    idempotentRun t e = some code := by
  unfold idempotentRun
  rw [h]
  exact QueryStreamFixedBlocks.decode_flat code

/-- Same bytes as the original proof-side selected idempotent witness. -/
theorem idempotentRun_generated {m : Circuit.Model} {hd : 0 < m.val 34}
    {M : SubexpPreparedQuartic.Modulus 3 (m.val 33)}
    {cache : RingProgram.ScalarCache 3 (m.val 33)}
    {half : RingProgram.ScalarCode 3 (m.val 33)} {e : LeafRingSetupProgram.Data}
    (hp : LeafRingSetupProgram.Produced m hd M cache half e) :
    idempotentRun (m.val 33) e = some (generatedCode hp).code :=
  idempotentRun_flat _ _ _ (generatedCode hp).bytes

/-- Exactly the source's paid positive-row recurrence, followed by zero
    extension to the declared fixed width. No recursion over binomial paths
    and no conversion by repeated increments of a large natural. -/
def cacheWordsRun (s : Native.Inputs) : List (List Bool) :=
  (LayoutProgramScalar.cacheIter s.height.length
    (LayoutProgramScalar.initialCache s.R)).map
    (fun w => w ++ List.replicate (s.width.length-w.length) false)

theorem cacheWordsRun_correct (s : Native.Inputs) :
    CacheCorrect s.height (unary s.R) s.width (cacheWordsRun s) := by
  let rows := LayoutProgramScalar.cacheIter s.height.length
    (LayoutProgramScalar.initialCache s.R)
  have hb (w : List Bool) (hw : w ∈ rows) : w.length ≤ s.width.length :=
    (LayoutProgramScalar.cacheIter_initial_word_length _ _ w hw).trans s.width_boot
  refine ⟨?_,?_,?_⟩
  · simp [cacheWordsRun, unary]
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    simp only [List.length_append,List.length_replicate]
    have := hb x hx
    omega
  · change (rows.map (fun w => w ++ List.replicate (s.width.length-w.length) false)).map
      BinaryArithmetic.toNat = (List.range (unary s.R).length).map
        (LayoutCoefficientRecurrence.H s.height.length)
    rw [List.map_map]
    have hzero (n : ℕ) : BinaryArithmetic.toNat (List.replicate n false) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, BinaryArithmetic.toNat, BinaryArithmetic.bitVal, ih]
    have hpad (w : List Bool) (n : ℕ) :
        BinaryArithmetic.toNat (w ++ List.replicate n false) =
          BinaryArithmetic.toNat w := by
      induction w with
      | nil => simpa using hzero n
      | cons b w ih => simp only [List.cons_append,BinaryArithmetic.toNat_cons,ih]
    have he : (rows.map (BinaryArithmetic.toNat ∘
      fun w => w ++ List.replicate (s.width.length-w.length) false)) =
        rows.map BinaryArithmetic.toNat := by
      apply List.map_congr_left
      intro w _
      exact hpad w _
    rw [he]
    simpa only [unary,List.length_replicate] using
      LayoutProgramScalar.cacheIter_initial_values s.height.length s.R

/-- Unique fixed-width bytes agree with the original existential witness,
    including at zero order. This witness is confined to the theorem. -/
theorem cacheWordsRun_eq (s : Native.Inputs) :
    cacheWordsRun s = cacheWords s :=
  cacheWords_eq s (cacheWordsRun_correct s)

#print axioms idempotentRun_flat
#print axioms idempotentRun_generated
#print axioms cacheWordsRun_correct
#print axioms cacheWordsRun_eq

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamProducedBytes
