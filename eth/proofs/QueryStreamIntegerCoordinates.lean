import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The canonical coordinate vector of an integer in a polynomial quotient.
The runtime data uses only a residue cast and the zero coefficient. -/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamIntegerCoordinates

open scoped BigOperators

/-- The constant coefficient is the signed residue, all higher coefficients zero. -/
def coordinates (t d : ℕ) (z : ℤ) : Fin d → ZMod (3^t) :=
  fun i => if i.val = 0 then (z : ZMod (3^t)) else 0

theorem residue_value (t : ℕ) (z : ℤ) :
    ((z : ZMod (3^t)).val : ℤ) = z % (3^t : ℕ) := by
  let : NeZero (3^t) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  exact ZMod.val_intCast z

theorem residue_bound (t : ℕ) (z : ℤ) : (z : ZMod (3^t)).val < 3^t := by
  let : NeZero (3^t) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  exact ZMod.val_lt _

/-- The explicit vector reconstructs the integer in any target with the
specified scalar embedding and a unit at basis index zero. -/
theorem reconstruct {A : Type*} [CommRing A] (t d : ℕ) (hd : 0 < d)
    (scalar : ZMod (3^t) →+* A) (basis : Fin d → A)
    (hzero : basis ⟨0,hd⟩ = 1) (z : ℤ) :
    (∑ i : Fin d, scalar (coordinates t d z i) * basis i) = (z : A) := by
  classical
  rw [Finset.sum_eq_single (⟨0,hd⟩ : Fin d)]
  · simp [coordinates, hzero, map_intCast]
  · intro i _ hi
    have h : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [coordinates,h]
  · simp

/-- Use the actual reconstruction map to identify its unique coordinates.
This is proof-only; the runtime does not invoke the inverse map. -/
theorem unique_coordinates {A : Type*} [CommRing A] (t d : ℕ) (hd : 0 < d)
    (scalar : ZMod (3^t) →+* A) (basis : Fin d → A)
    (hzero : basis ⟨0,hd⟩ = 1)
    (decode : (Fin d → ZMod (3^t)) → A) (hinj : Function.Injective decode)
    (hdecode : ∀ c, decode c = ∑ i : Fin d, scalar (c i) * basis i)
    (c : Fin d → ZMod (3^t)) (z : ℤ) (hz : decode c = (z : A)) :
    coordinates t d z = c := by
  apply hinj
  rw [hdecode, reconstruct t d hd scalar basis hzero z, hz]

example : List.ofFn (fun i : Fin 3 => (coordinates 4 3 (-17) i).val) = [64,0,0] := by decide
example : List.ofFn (fun i : Fin 2 => (coordinates 2 2 20 i).val) = [2,0] := by decide
example : List.ofFn (fun i : Fin 2 => (coordinates 0 2 (-100) i).val) = [0,0] := by decide
example : List.ofFn (fun i : Fin 0 => (coordinates 4 0 8 i).val) = [] := by decide

#print axioms residue_value
#print axioms residue_bound
#print axioms reconstruct
#print axioms unique_coordinates

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamIntegerCoordinates
