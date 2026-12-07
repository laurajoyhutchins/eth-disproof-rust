import GirAdviceBound

/-! Mazor--Pass Section 5.1: deterministic incidence placement. -/
namespace GIR.Embedding
open GIR.RobustRetrieval

abbrev Address := List Nat
abbrev Edge := Nat × Nat
abbrev Pair := Address × Address

def digits (g : Nat) : Nat → Nat → Address
  | 0, _ => []
  | u+1, j => j%g :: digits g u (j/g)

def vertexColor (g u j : Nat) : Address := digits g u (j % g^u)

def predType (g u : Nat) (row : List Nat) : List Address :=
  (row.map (vertexColor g u)).mergeSort

/-- Round-robin within each neighbor-address multiset, as in the paper. -/
def predColors (g u : Nat) (rows : List (List Nat)) : List Address :=
  (rows.zipIdx).map fun (row,i) => vertexColor g u
    ((rows.take i).countP (fun r => predType g u r == predType g u row))

def edges (rows : List (List Nat)) : List Edge :=
  (rows.zipIdx).flatMap fun (row,i) => row.map (fun j => (i,j))

/-- The swap labels are determined by the two endpoint colors and slot bits. -/
def swap : Mask → Address → Address → Pair
  | b::bs, x::xs, y::ys =>
    let (l,r) := swap bs xs ys
    if b then (y::l,x::r) else (x::l,y::r)
  | _,_,_ => ([],[])

theorem swap_involution (s : Mask) (x y : Address)
    (hx : s.length = x.length) (hy : s.length = y.length) :
    swap s (swap s x y).1 (swap s x y).2 = (x,y) := by
  induction s generalizing x y with
  | nil => cases x <;> cases y <;> simp_all [swap]
  | cons b s ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        have h := ih x y (by simpa using hx) (by simpa using hy)
        cases b <;> simp [swap,h]

def distance : Address → Address → Nat
  | a::as,b::bs => (if a != b then 1 else 0) + distance as bs
  | _,_ => 0

/-- Decoder reads from a slot with differing bit land in the reader's
    cluster; equal bits may land only in the requested variable's cluster. -/
theorem swap_local (s t : Mask) (x y : Address)
    (hs : s.length = t.length) (hx : s.length = x.length) (hy : s.length = y.length) :
    distance (swap s x y).2 (swap t x y).1 + hamming s t ≤ s.length := by
  induction s generalizing t x y with
  | nil => cases t <;> cases x <;> cases y <;> simp_all [swap,distance,hamming]
  | cons b s ih =>
    cases t with
    | nil => simp at hs
    | cons c t =>
      cases x with
      | nil => simp at hx
      | cons a x =>
        cases y with
        | nil => simp at hy
        | cons z y =>
          have h := ih t x y (by simpa using hs) (by simpa using hx) (by simpa using hy)
          by_cases he : a = z
          · subst z; cases b <;> cases c <;> simp [swap,distance,hamming] <;> omega
          · have he' : z ≠ a := Ne.symm he
            cases b <;> cases c <;> simp [swap,distance,hamming,he,he'] <;> omega

/-- Unrank weight-j masks by the zero-prefix binomial count. No list of
    all masks is constructed. Ordering agrees with the zero-first enumeration. -/
def unrank : Nat → Nat → Nat → Mask
  | 0,_,_ => []
  | n+1,j,r =>
    let z := (statsRun n j).1
    if r < z then false :: unrank n j r else true :: unrank n (j-1) (r-z)

theorem unrank_length (n j r : Nat) : (unrank n j r).length = n := by
  induction n generalizing j r with
  | zero => rfl
  | succ n ih => unfold unrank; dsimp only; split <;> simp [ih]

theorem unrank_weight (n j r : Nat) (hr : r < binom n j) :
    weight (unrank n j r) = j := by
  induction n generalizing j r with
  | zero => cases j <;> simp_all [binom,unrank,weight]
  | succ n ih =>
    cases j with
    | zero =>
      have h : r < binom n 0 := by simpa [binom_zero] using hr
      simp [unrank,statsRun_correct,h,weight,ih 0 r h]
    | succ j =>
      rw [binom] at hr
      unfold unrank
      simp only [statsRun_correct]
      split
      · simp [weight,ih _ _ (by assumption)]
      · have hh : r-binom n (j+1) < binom n j := by omega
        simp [weight,ih j _ hh]; omega

theorem unrank_injective (n j r t : Nat) (hr : r < binom n j) (ht : t < binom n j)
    (h : unrank n j r = unrank n j t) : r = t := by
  induction n generalizing j r t with
  | zero => cases j <;> simp_all [binom] <;> omega
  | succ n ih =>
    cases j with
    | zero => simp [binom_zero] at hr ht; omega
    | succ j =>
      rw [binom] at hr ht
      simp only [unrank,statsRun_correct] at h
      split at h <;> split at h <;> simp_all only [List.cons.injEq, Bool.false_eq_true,
        Bool.true_eq_false, false_and, true_and]
      · exact ih _ _ _ (by assumption) (by assumption) h
      · have he := ih j (r-binom n (j+1)) (t-binom n (j+1)) (by omega) (by omega) h
        omega

structure Slot where
  edge : Edge
  block : Nat
  labels : Pair
  mask : Mask
  deriving DecidableEq, Repr, Inhabited

structure Placement where
  g : Nat
  k : Nat
  variables : List Address
  predicates : List Address
  slots : List Slot
  deriving Repr

def pairOf (xs ps : List Address) (e : Edge) : Pair := (xs[e.2]!,ps[e.1]!)

def copyKey (s : Slot) : Nat × Pair := (s.block,s.labels)

def place (g k n : Nat) (rows : List (List Nat)) : Placement :=
  let xs := (List.range n).map (vertexColor g (2*k))
  let ps := predColors g (2*k) rows
  let es := edges rows
  let L := databaseSizeRun k
  let slots := es.zipIdx |>.map fun (e,i) =>
    let (x,y) := pairOf xs ps e
    let rank := (es.take i).countP (fun f => pairOf xs ps f == (x,y))
    let s := unrank (2*k) k (rank%L)
    ⟨e,rank/L,swap s x y,s⟩
  ⟨g,k,xs,ps,slots⟩

/-- Only occupied RIR copies are materialized. Empty copies contain zeros
    and can be omitted without changing any hint or decoder. -/
def copies (p : Placement) : List (List Slot) :=
  (p.slots.map copyKey).eraseDups |>.map fun key =>
    p.slots.filter (fun s => copyKey s == key)

def validGraph (n : Nat) (rows : List (List Nat)) : Bool :=
  rows.all (fun row => row.length ≤ 3 && row.Nodup && row.all (· < n)) &&
  (List.range n).all (fun j => (edges rows).countP (fun e => e.2 == j) ≤ 3)

/-- Finite admission of the actual placement: check conservation, compatibility,
    collision freedom and the quantitative variable cluster cap. -/
def placementOK (n : Nat) (rows : List (List Nat)) (p : Placement) : Bool :=
  decide (2 ≤ p.g ∧ 0 < p.k ∧ p.variables.length = n ∧
    p.predicates.length = rows.length ∧ p.slots.map Slot.edge = edges rows) &&
  (p.variables ++ p.predicates).all (fun a => a.length == 2*p.k && a.all (· < p.g)) &&
  p.slots.all (fun s => s.mask.length == 2*p.k && weight s.mask == p.k &&
    swap s.mask s.labels.1 s.labels.2 == pairOf p.variables p.predicates s.edge) &&
  (copies p).all (fun c => (c.map Slot.mask).Nodup) &&
  (List.range (2*p.k)).all (fun a => (List.range p.g).all fun c =>
    p.variables.countP (fun x => x[a]! == c) ≤ n/p.g + p.g^(2*p.k))

/-- Exact finite load receipts. The type count uses only types occurring in
    the actual formula. No enumeration of all K^2 color pairs is needed. -/
def balanceOK (n : Nat) (rows : List (List Nat)) (p : Placement) : Bool :=
  let K := p.g^(2*p.k)
  let types := (rows.map (predType p.g (2*p.k))).eraseDups.length
  let pairs := p.slots.map (fun s => pairOf p.variables p.predicates s.edge)
  let peak := (pairs.eraseDups.map (fun a => pairs.countP (· == a))).foldl max 0
  let L := databaseSizeRun p.k
  decide (K*peak ≤ 3*((n+K-1)/K)+3*K*types ∧
    (copies p).length ≤ ((peak+L-1)/L)*K^2)

/-- Check the actual copy overhead, including final partly filled blocks.
    The local RIR budget alone is insufficient for small graph sizes. -/
def globalBudgetOK (n d a b : Nat) (p : Placement) : Bool :=
  compactBudgetOK p.k d a (4*b) &&
    decide (b*((copies p).length*adviceSizeRun p.k d) ≤ a*n)

theorem globalBudget_bound (n d a b : Nat) (p : Placement)
    (h : globalBudgetOK n d a b p = true) :
    b*((copies p).length*packetLength p.k d) ≤ a*n := by
  have h' := (Bool.and_eq_true_iff.mp h).2
  have he := of_decide_eq_true h'
  rw [adviceSizeRun_eq] at he
  exact he

/-- Compose the already verified RIR far-read bound with the swap distance. -/
theorem compatible_far {a b : Nat} (par : Parameters a b) (s t : Mask)
    (x y : Address) (hs : s ∈ addresses par.k) (ht : t ∈ addresses par.k)
    (hx : s.length = x.length) (hy : s.length = y.length) (hr : par.d < miss s t) :
    b*distance (swap s x y).2 (swap t x y).1 ≤ a*(2*par.k) := by
  have hsk := (mem_addresses par.k s).mp hs
  have htk := (mem_addresses par.k t).mp ht
  have hlocal := swap_local s t x y (hsk.1.trans htk.1.symm) hx hy
  have hfar := parameters_far par s t hs ht hr
  have hb := Nat.mul_le_mul_left b hlocal
  rw [Nat.mul_add,hsk.1] at hb
  have he := Nat.sub_mul b a (2*par.k)
  omega

#eval placementOK 4 [[0,1],[1,2],[2,3],[3,0]]
    (place 2 1 4 [[0,1],[1,2],[2,3],[3,0]])
#eval balanceOK 4 [[0,1],[1,2],[2,3],[3,0]]
    (place 2 1 4 [[0,1],[1,2],[2,3],[3,0]])
example : validGraph 4 [[0,1],[1,2],[2,3],[3,0]] = true := by decide
example : unrank 4 2 5 = [true,true,false,false] := by decide

#print axioms swap_involution
#print axioms swap_local
#print axioms unrank_length
#print axioms unrank_weight
#print axioms unrank_injective
#print axioms globalBudget_bound
#print axioms compatible_far
end GIR.Embedding
