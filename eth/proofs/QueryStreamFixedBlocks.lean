import Lean

/-! A choice-free parser for the actual coefficient-major fixed-width ABI.
The parser rejects both truncated and trailing input; proofs are erased. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFixedBlocks

abbrev Word (B : Nat) := { xs : List Bool // xs.length = B }
abbrev Code (d B : Nat) := Fin d → Word B

def flat {d B : Nat} (x : Code d B) : List Bool :=
  (List.ofFn fun i => (x i).val).flatten

theorem flat_succ {d B : Nat} (x : Code (d+1) B) :
    flat x = (x 0).val ++ flat (fun i : Fin d => x i.succ) := by
  simp only [flat, List.ofFn_succ, List.flatten_cons]

theorem flat_length {d B : Nat} (x : Code d B) : (flat x).length = d*B := by
  induction d with
  | zero => simp [flat]
  | succ d ih => rw [flat_succ, List.length_append, (x 0).property, ih, Nat.succ_mul]; omega

/-- Extract the first B bits and advance by B. The length invariant permits
    a dependent typed word without padding, default values or witness choice. -/
def decodeExact (B : Nat) : (d : Nat) → (xs : List Bool) →
    xs.length = d*B → Code d B
  | 0, _, _ => fun i => Fin.elim0 i
  | d+1, xs, h =>
    let first : Word B := ⟨xs.take B, by
      rw [List.length_take, Nat.min_eq_left]; rw [h, Nat.succ_mul]; omega⟩
    let rest := decodeExact B d (xs.drop B) (by rw [List.length_drop, h, Nat.succ_mul]; omega)
    fun i => Fin.cases first rest i

theorem flat_decodeExact (B d : Nat) (xs : List Bool) (h : xs.length = d*B) :
    flat (decodeExact B d xs h) = xs := by
  induction d generalizing xs with
  | zero => have he : xs = [] := by simpa using h
            subst xs
            rfl
  | succ d ih =>
    rw [flat_succ]
    change xs.take B ++ flat (decodeExact B d (xs.drop B) _) = xs
    rw [ih]
    exact List.take_append_drop B xs

theorem decodeExact_flat {B d : Nat} (x : Code d B) :
    decodeExact B d (flat x) (flat_length x) = x := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Subtype.ext
      change (flat x).take B = (x 0).val
      rw [flat_succ, List.take_append_of_le_length (by rw [(x 0).property]; exact Nat.le_refl _) ]
      exact (congrArg (fun n => List.take n (x 0).val) (x 0).property.symm).trans List.take_length
    · change decodeExact B d ((flat x).drop B) _ j = x j.succ
      have he : (flat x).drop B = flat (fun k : Fin d => x k.succ) := by
        rw [flat_succ, List.drop_append_of_le_length (by rw [(x 0).property]; exact Nat.le_refl _)]
        have hz : (x 0).val.drop B = [] :=
          (congrArg (fun n => List.drop n (x 0).val) (x 0).property.symm).trans List.drop_length
        rw [hz, List.nil_append]
      have hr : decodeExact B d ((flat x).drop B) (by rw [he, flat_length]) =
          (fun k : Fin d => x k.succ) := by
        have aux (ys zs : List Bool) (hy : ys.length = d*B) (hz : zs.length = d*B) (eq : ys = zs) :
            decodeExact B d ys hy = decodeExact B d zs hz := by subst zs; rfl
        exact (aux _ _ _ _ he).trans (ih _)
      exact congrFun hr j

def decode (B d : Nat) (xs : List Bool) : Option (Code d B) :=
  if h : xs.length = d*B then some (decodeExact B d xs h) else none

theorem decode_flat {B d : Nat} (x : Code d B) :
    decode B d (flat x) = some x := by
  rw [decode, dite_eq_left (flat_length x), decodeExact_flat]

theorem decode_sound {B d : Nat} {xs : List Bool} {x : Code d B}
    (h : decode B d xs = some x) : flat x = xs := by
  unfold decode at h
  split at h
  · obtain rfl := Option.some.inj h
    exact flat_decodeExact _ _ _ _
  · contradiction

theorem decode_none_iff (B d : Nat) (xs : List Bool) :
    decode B d xs = none ↔ xs.length ≠ d*B := by
  unfold decode
  split <;> simp_all

example : (decode 2 2 [true,false,false,true]).map flat = some [true,false,false,true] := by decide
example : (decode 2 2 [true,false,false]).isNone = true := by decide
example : (decode 2 2 [true,false,false,true,true]).isNone = true := by decide
example : (decode 0 3 []).map flat = some [] := by decide
example : (decode 3 0 []).map flat = some [] := by decide

#print axioms flat_length
#print axioms flat_decodeExact
#print axioms decodeExact_flat
#print axioms decode_flat
#print axioms decode_sound
#print axioms decode_none_iff

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamFixedBlocks
