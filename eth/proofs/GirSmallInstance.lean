import GirPreparedRetrieval

/-! Candidate finite-size branch for the same geographic counting engine.
No RIR data is needed: put all variables and readers in color zero and
retrieve every requested variable directly. Pending qualification. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def directPrepared (g k n : Nat) (f : Formula) : Prepared :=
  let u := 2*k
  let addr := List.replicate u (0 : Nat)
  let p : Placement := ⟨g,k,List.replicate n addr,List.replicate f.length addr,[]⟩
  let ins := f.zipIdx.flatMap fun (row,i) => row.map fun (j,positive) =>
    (⟨(i,j),0,[],positive,[⟨j,1,List.replicate u 0⟩]⟩ : Incidence)
  -- A single empty block preserves the runtime advice index 0.
  -- Its width is zero, and it stores no hints or data slots.
  ⟨p,[],[[]],ins,0⟩

/-- Both branches use countPrepared. The direct branch has zero advice,
    all marker degrees zero and cap zero; it is not the test oracle. -/
def directRun (g k n : Nat) (f : Formula) : Option Nat := do
  if !(2 ≤ g && 0 < k) || !validGraph n (f.map (List.map Prod.fst)) then none else
    let p := directPrepared g k n f
    if !supportOK p 0 then none else
      let z := countPrepared p 0
      if z < 0 then none else some z.toNat

def scheduledRun (a b g n : Nat) (f : Formula) : Option Nat :=
  if !(0 < a && 2*a < b && 2 ≤ g) then none else
    let k := universalK (4*b)
    if n < paddingThreshold g k then directRun g k n f
    else admittedRun a b g n f

theorem direct_advice_zero_width (g k n : Nat) (f : Formula) :
    (directPrepared g k n f).keys = [] ∧ (directPrepared g k n f).blocks = [[]] := by
  exact ⟨rfl,rfl⟩

theorem direct_domains_empty (g k n : Nat) (f : Formula) :
    hintDomains (directPrepared g k n f) = [] := rfl

theorem direct_checks (g k n : Nat) (f : Formula) (eta gamma : Hints)
    (axis color : Nat) (x : Nat → Bool) :
    localChecks (directPrepared g k n f) eta gamma axis color x = true := rfl


theorem direct_incidence_origin (g k n : Nat) (f : Formula) (i : Incidence)
    (hi : i ∈ (directPrepared g k n f).incidences) :
    ∃ row j b, i = ⟨(row,j),0,[],b,[⟨j,1,List.replicate (2*k) 0⟩]⟩ := by
  unfold directPrepared at hi
  obtain ⟨z,_hz,he⟩ := List.mem_flatMap.mp hi
  obtain ⟨l,_hl,rfl⟩ := List.mem_map.mp he
  exact ⟨z.2,l.1,l.2,rfl⟩

theorem direct_support (g k n : Nat) (f : Formula) :
    supportOK (directPrepared g k n f) 0 = true := by
  unfold supportOK
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
    simp [directPrepared]
  · apply decide_eq_true
    have h : ((directPrepared g k n f).incidences.map
        (fun i => (i.terms.map (fun t => t.degree.sum)).foldl max 0)).sum = 0 := by
      apply GIR.IndexedBlocks.sum_zero_of_all
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
      simp
    simp [h]

theorem direct_recover (g k n : Nat) (f : Formula) (i : Incidence)
    (hi : i ∈ (directPrepared g k n f).incidences) (axis : Nat) (x : Nat → Bool) :
    let p := directPrepared g k n f
    atOne (linearPart p (preparedAdvice p x) axis false i x) +
      atOne (linearPart p (preparedAdvice p x) axis true i x) =
      (if x i.edge.2 then 1 else 0) := by
  obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
  dsimp only
  rw [linearParts_atOne]
  cases hx : x j <;>
    simp [directPrepared,preparedAdvice,hintVector,GIR.Linear.constant,signedFold,lookup,weight,hx]

theorem direct_cluster_bound (g k n C : Nat) (f : Formula) (hn : n ≤ C)
    (axis color : Nat) :
    (directPrepared g k n f).placement.variables.countP (fun x => x[axis]! == color)
      ≤ n/g+C := by
  calc
    _ ≤ (directPrepared g k n f).placement.variables.length := List.countP_le_length
    _ = n := by simp [directPrepared]
    _ ≤ n/g+C := Nat.le_trans hn (Nat.le_add_left C _)

theorem direct_advice_bits_zero (g k n : Nat) (f : Formula) :
    (directPrepared g k n f).blocks.length *
      (directPrepared g k n f).keys.length * packetWidth k = 0 := by
  simp [directPrepared]

theorem direct_advice_actual (g k n : Nat) (f : Formula) (x : Nat → Bool) :
    preparedAdvice (directPrepared g k n f) x = [[]] := rfl

#print axioms direct_advice_bits_zero
#print axioms direct_advice_actual
#print axioms direct_incidence_origin
#print axioms direct_support
#print axioms direct_recover
#print axioms direct_cluster_bound

-- Deliberately only small illustrative dimensions; the actual schedule
-- uses the same uniform geographic width as the large-instance branch.
#eval do
  let cases : List (Nat × Formula × Nat) :=
    [(2,[[(0,true),(1,true)]],3),(1,[[]],0),(2,[],4),(2,[[(0,true)],[(0,false)]],0)]
  for (n,f,expected) in cases do
    if directRun 2 1 n f != some expected then
      throw (IO.userError "directRun differential fixture failed")
  if directRun 2 1 1 [[(0,true),(0,false)]] != none then
    throw (IO.userError "directRun invalid-graph refusal failed")
  IO.println "four direct counting fixtures and one invalid-graph refusal passed"

end GIR.Counting
