import GirRobustRetrieval

/-! Draft GIR proof obligations. Unqualified; never import into production. -/
set_option autoImplicit false

namespace GIR.ProofObligations
open GIR.RobustRetrieval

-- Section 6, Lemma 10: occurrence copies plus directed implication cycles.
-- A separate multiplier accounts for declared-but-unused variables.
structure CNF where
  n : Nat
  clauses : List (List (Fin n × Bool))

def cnfCount (F : CNF) : Nat :=
  ((words F.n).filter (fun bits =>
    F.clauses.all (fun C =>
      C.any (fun l => bits[l.1.val]?.getD false == l.2)))).length

def width3 (F : CNF) : Prop := ∀ C ∈ F.clauses, C.length ≤ 3

def occurrences (F : CNF) (j : Fin F.n) : Nat :=
  (F.clauses.foldl (fun acc C => acc + (C.filter (fun l => l.1 == j)).length) 0)

structure OccurrenceReduction where
  output : CNF
  unused : Nat

theorem assignment_constant_of_cyclic_implications (n : Nat) (hn : 0 < n)
    (x : Fin n → Bool)
    (h : ∀ j : Fin n, x j = true →
      x ⟨(j.val+1)%n, Nat.mod_lt _ hn⟩ = true) :
    ∀ i j, x i = x j := by
  sorry

/-- Number each literal occurrence in clause order. -/
def occurrenceEntries (F : CNF) : List (Nat × (Fin F.n × Bool)) :=
  (List.finRange F.clauses.length).flatMap fun i =>
    (F.clauses[i.val]'i.isLt).map (fun l => (i.val,l))

def occurrenceIndices (F : CNF) (j : Fin F.n) :
    List (Fin (occurrenceEntries F).length) :=
  (List.finRange (occurrenceEntries F).length).filter fun i =>
    ((occurrenceEntries F)[i.val]'i.isLt).2.1 == j

/-- One variable per occurrence, with a directed cycle per original variable. -/
def reduceOccurrences (F : CNF) : OccurrenceReduction :=
  let es := occurrenceEntries F
  let ids := List.finRange es.length
  let copied := (List.range F.clauses.length).map fun c =>
    (ids.filter (fun i => (es[i.val]'i.isLt).1 == c)).map fun i =>
      (i, (es[i.val]'i.isLt).2.2)
  let cycles := ids.filterMap fun i =>
    let group := occurrenceIndices F (es[i.val]'i.isLt).2.1
    let next := (group.find? (fun j => i.val < j.val)).orElse (fun _ => group.head?)
    next.map fun j => [(i,false),(j,true)]
  { output := ⟨es.length, copied ++ cycles⟩
    unused := ((List.finRange F.n).filter (fun j => (occurrenceIndices F j).isEmpty)).length }

theorem reduceOccurrences_width3 (F : CNF) (h : width3 F) :
    width3 (reduceOccurrences F).output := by
  sorry

theorem reduceOccurrences_occurrences_le_three (F : CNF) :
    ∀ j, occurrences (reduceOccurrences F).output j ≤ 3 := by
  sorry

theorem reduceOccurrences_variables_le_three_mul_clauses (F : CNF) (h : width3 F) :
    (reduceOccurrences F).output.n ≤ 3*F.clauses.length := by
  sorry

theorem cnfCount_eq_unused_mul_reducedCount (F : CNF) :
    cnfCount F = 2^(reduceOccurrences F).unused * cnfCount (reduceOccurrences F).output := by
  sorry

end GIR.ProofObligations
