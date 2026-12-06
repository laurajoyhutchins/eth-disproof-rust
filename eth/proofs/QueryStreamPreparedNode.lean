import QueryStreamConstructiveLeaf

/-! Hoist immutable source-row compilation and factor dispatch to a node
boundary. The sparse table follows actual addressed plan entries. Only
assignment bits and the correction support vary during a numerical visit.
The original qualified source functions remain exact reference targets. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedNode

open OAI SqrtLog SubexpLiftRing SubexpQuarticRing SubexpSymbolicCost
open LayoutProgram LeafProgram
open IdempotentApplyProgram.Steps MomentsProgram TruncatedRingProgram
open QueryStreamConstructiveLeaf

/-- A missing key evaluates the original producer, rather than using an
    assumed zero. The expensive fallback is not evaluated on a hit. -/
def lookupRun {K V : Type*} [DecidableEq K] (key : K) :
    List (K × V) → Option V
  | [] => none
  | (k,v) :: rest => if key = k then some v else lookupRun key rest

def getRun {K V : Type*} [DecidableEq K] (compute : K → V)
    (table : List (K × V)) (key : K) : V :=
  match lookupRun key table with
  | some v => v
  | none => compute key

theorem getRun_mapped {K V : Type*} [DecidableEq K] (compute : K → V)
    (keys : List K) (key : K) :
    getRun compute (keys.map fun k => (k,compute k)) key = compute key := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : key = k
    · simp [getRun, lookupRun, h]
    · simpa only [getRun, List.map_cons, lookupRun, if_neg h] using ih

section Node

variable {r Q n d : ℕ}

abbrev RowBundle (q : Factor.Spec r Q n d) :=
  List.Vector (DensePolynomialProgram.Fixed.Array (baseWidth 3 q.p.t) d (q.p.R+1)) n

/-- Compile the full owner row family without inspecting assignment bits. -/
def bundleRun (q : Factor.Spec r Q n d) (key : ℕ × ℕ) : RowBundle q :=
  List.Vector.ofFn fun owner : Fin n =>
    ⟨coefficientRowRun q.p q.ps q.packing n key.1 key.2 owner.val,
      coefficientRowRun_length q.p q.ps q.packing n key.1 key.2 owner.val⟩

/-- Each native addressed pair contributes at most one factor/literal key
    after duplicate removal. No dense factor-by-variable grid is needed. -/
def rowKeys (q : Factor.Spec r Q n d) : List (ℕ × ℕ) :=
  (q.ps.map (fun a => (a.2 - n,a.1))).eraseDups

/-- One immutable context, one constant dictionary, factor kinds, and the
    addressed source-row bundles. Proofs do not add runtime fields. -/
structure PreparedNode (q : Factor.Spec r Q n d) where
  context : Context 3 q.p.t n d
  one : FactorRaw 3 q.p.t n d
  kinds : List.Vector (FactorKind 3 q.p.t n d) (q.rows.length+1)
  rows : List ((ℕ × ℕ) × RowBundle q)
  context_eq : context = sourceContextRun q
  one_eq : one = highIncidenceRun q.u q.J
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache).oneRun.1
  kinds_eq : ∀ i, kinds.get i = sourceFactorKind q i.val
  rows_eq : rows = (rowKeys q).map (fun k => (k,bundleRun q k))

def prepareNodeRun (q : Factor.Spec r Q n d) : PreparedNode q where
  context := sourceContextRun q
  one := highIncidenceRun q.u q.J
    (SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache).oneRun.1
  kinds := List.Vector.ofFn fun i => sourceFactorKind q i.val
  rows := (rowKeys q).map fun k => (k,bundleRun q k)
  context_eq := rfl
  one_eq := rfl
  kinds_eq := by intro i; simp
  rows_eq := rfl

namespace PreparedNode

variable {q : Factor.Spec r Q n d}

def kindRun (p : PreparedNode q) (f : ℕ) : FactorKind 3 q.p.t n d :=
  if hf : f < q.rows.length+1 then p.kinds.get ⟨f,hf⟩ else sourceFactorKind q f

theorem kindRun_eq (p : PreparedNode q) (f : ℕ) :
    p.kindRun f = sourceFactorKind q f := by
  unfold kindRun
  split_ifs with hf
  · exact p.kinds_eq _
  · rfl

def rowRun (p : PreparedNode q) (f j : ℕ) : RowBundle q :=
  getRun (bundleRun q) p.rows (f,j)

theorem rowRun_eq (p : PreparedNode q) (f j : ℕ) :
    p.rowRun f j = bundleRun q (f,j) := by
  unfold rowRun
  rw [p.rows_eq]
  exact getRun_mapped (bundleRun q) (rowKeys q) (f,j)

/-- Combine the already compiled coefficient arrays with the current
    assignment. No coefficient generation is performed on a cache hit. -/
def pairedRun (p : PreparedNode q) (f j : ℕ) (x : Fin n → Bool) :
    List (DensePolynomialProgram.Fixed.Array (baseWidth 3 q.p.t) d (q.p.R+1) × Bool) :=
  let stored := p.rowRun f j
  List.ofFn fun owner : Fin n => (stored.get owner,x owner)

theorem pairedRun_eq (p : PreparedNode q) (f j : ℕ) (x : Fin n → Bool) :
    p.pairedRun f j x = pairedCoefficientRows q.p q.ps q.packing n f j x := by
  unfold pairedRun
  rw [p.rowRun_eq]
  simp [bundleRun, pairedCoefficientRows]

def incidenceRun (p : PreparedNode q) (H U : Finset (Fin n))
    (x : Fin n → Bool) (f : ℕ) (j : Fin n) : FactorRaw 3 q.p.t n d :=
  let ops := SqrtLog.RingProgram.modelProgram q.p.t q.p.model q.p.modulus q.p.cache
  if j ∈ H then
    highIncidenceRun q.u q.J (if x j then ops.oneRun.1 else ops.zeroRun.1)
  else
    let rows := p.pairedRun f j.val x
    let h : rows.length = n := by simp [rows, pairedRun]
    let correction : Finset (Fin rows.length) :=
      cast (congrArg (fun k => Finset (Fin k)) h.symm) U
    reindexFactorRaw h
      (lowIncidenceRun q.p.t q.p.model q.p.modulus q.p.cache q.J
        (q.p.R+1) q.theta rows correction)

theorem incidenceRun_eq (p : PreparedNode q) (H U : Finset (Fin n))
    (x : Fin n → Bool) (f : ℕ) (j : Fin n) :
    p.incidenceRun H U x f j = sourceIncidenceRun q H U x f j := by
  unfold incidenceRun sourceIncidenceRun
  split_ifs
  · rfl
  · rw [p.pairedRun_eq]

def productRun (p : PreparedNode q) (H U : Finset (Fin n))
    (x : Fin n → Bool) (ids : List ℕ) : FactorRaw 3 q.p.t n d :=
  factorProductRun p.context q.minus p.one (p.incidenceRun H U x) p.kindRun ids

theorem productRun_eq (p : PreparedNode q) (H U : Finset (Fin n))
    (x : Fin n → Bool) (ids : List ℕ) :
    p.productRun H U x ids = sourceProductRun q H U x ids := by
  unfold productRun sourceProductRun
  rw [p.context_eq,p.one_eq]
  have hi : p.incidenceRun H U x = sourceIncidenceRun q H U x := by
    funext f j
    exact p.incidenceRun_eq H U x f j
  have hk : p.kindRun = sourceFactorKind q := by
    funext f
    exact p.kindRun_eq f
  rw [hi,hk]

/-- Exact number of stored bundle entries (before counting their coefficients).
    Each has n rows of R+1 coefficient slots. This is a logical count, not
    a claim about compiler object sizes or total peak storage. -/
theorem rowBundleCount (p : PreparedNode q) :
    p.rows.length = (rowKeys q).length := by rw [p.rows_eq]; simp

theorem rowSlotCount (p : PreparedNode q) :
    p.rows.length * n * (q.p.R+1) = (rowKeys q).length * n * (q.p.R+1) := by
  rw [p.rowBundleCount]

end PreparedNode
end Node

example : getRun (fun x : ℕ => x+10) [(1,11),(2,12)] 1 = 11 := by decide
example : getRun (fun x : ℕ => x+10) [(1,11),(2,12)] 3 = 13 := by decide

#print axioms getRun_mapped
#print axioms PreparedNode.rowRun_eq
#print axioms PreparedNode.pairedRun_eq
#print axioms PreparedNode.incidenceRun_eq
#print axioms PreparedNode.productRun_eq
#print axioms PreparedNode.rowSlotCount

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.QueryStreamPreparedNode
