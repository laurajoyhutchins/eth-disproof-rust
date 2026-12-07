import OrientationFixtures

/-! Candidate contract boundary checks. These are finite tests, not the
    acceptance theorem or the independent checker. -/
open GIR.Contract.V1

#guard cnfCount ⟨0, []⟩ == 1
#guard cnfCount ⟨0, [[]]⟩ == 0
#guard cnfCount ⟨3, []⟩ == 8
#guard cnfCount ⟨2, [[(0, true), (0, false)]]⟩ == 4
#guard cnfCount ⟨2, [[(0, true), (0, true)]]⟩ == 2
#guard cnfCount ⟨2, [[(0, true)], [(0, false)]]⟩ == 0
#guard occurrences ⟨2, [[(0, true), (0, false), (0, true)]]⟩ 0 == 3
#guard encodeCNF ⟨0, []⟩ == [false,false]
#guard encodeCNF ⟨1, [[(0,true)]]⟩ == [true,false,true,false,true,false,false,true]
#guard encodeAnswer 0 == [false]
#guard encodeAnswer 6 == [false,true,true]

#print axioms GIR.Contract.V1.cnfCount
#print axioms GIR.Contract.V1.encodeCNF
#print axioms GIR.Contract.V1.encodeAnswer
#print axioms GIR.Contract.V1.bounded3
#print axioms GIR.Contract.V1.Program.toFinTM2
#print axioms GIR.Contract.V1.HaltsWithin
#print axioms GIR.Contract.V1.Accepts
#print axioms GIR.Contract.V1.LeafAccepts
