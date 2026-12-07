import GirRobustRetrievalPacket

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

theorem hintAt_add (db : List Mask) (f g : Mask → Int) (s : Mask) :
    hintAt db (fun t => f t + g t) s = hintAt db f s + hintAt db g s := by
  sorry

theorem hintAt_mul (db : List Mask) (f : Mask → Int) (s : Mask) (z : Int) :
    hintAt db (fun t => z * f t) s = z * hintAt db f s := by
  sorry

theorem decodeTable_add (k d : Nat) (s : Mask) (a b : List Int)
    (f g : (t : Mask) → d < miss s t → Int)
    (ha : a.length = (hintKeys (2*k) d).length)
    (hb : b.length = a.length) :
    decodeTable k d s (List.zipWith (· + ·) a b) (fun t h => f t h + g t h) =
      decodeTable k d s a f + decodeTable k d s b g := by
  sorry

theorem decodeTable_mul (k d : Nat) (s : Mask) (a : List Int)
    (f : (t : Mask) → d < miss s t → Int) (z : Int) :
    decodeTable k d s (a.map (z * ·)) (fun t h => z * f t h) =
      z * decodeTable k d s a f := by
  sorry

end GIR.ProofObligations
