import GirCoefficientAlgebra

/-! Exact coefficient-level expansion of the actual independent cluster sums.
    Exponentially large expansion lists are proof specifications only. -/
namespace GIR.Counting
open GIR.RobustRetrieval

def sumPolys (ps : List Poly) : Poly := ps.foldl add []

private theorem observe_sumFold (w : Exponent → Int) (ps : List Poly) (acc : Poly) :
    observe w (ps.foldl add acc) = observe w acc+(ps.map (observe w)).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,observe_add,List.map_cons,List.sum_cons]
    omega

theorem observe_sumPolys (w : Exponent → Int) (ps : List Poly) :
    observe w (sumPolys ps) = (ps.map (observe w)).sum := by
  unfold sumPolys
  rw [observe_sumFold]
  simp [observe]

/-- Multiplication distributes over an arbitrary finite sum, with no
    assumption that the input polynomials are normalized. -/
theorem observe_mul_sum (w : Exponent → Int) (p : Poly) (ps : List Poly) :
    observe w (mul p (sumPolys ps)) = (ps.map fun q => observe w (mul p q)).sum := by
  rw [polyEq_mul_comm p (sumPolys ps) w,observe_mul,observe_sumPolys]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [polyEq_mul_comm p q w,observe_mul]

/-- Push a test functional through the actual left-associated product. -/
def foldWeight (w : Exponent → Int) : List Poly → Exponent → Int
  | [] => w
  | q::qs => fun e => observe (fun f => foldWeight w qs (List.zipWith (·+·) e f)) q

theorem observe_fold_mul (w : Exponent → Int) (ps : List Poly) (acc : Poly) :
    observe w (ps.foldl mul acc) = observe (foldWeight w ps) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons,ih,observe_mul]
    rfl

/-- Specification of independent choices of one local contribution per
    cluster. The actual countPrepared never constructs this list. -/
def expandProducts (acc : Poly) : List (List Poly) → List Poly
  | [] => [acc]
  | dom::rest => dom.flatMap fun q => expandProducts (mul acc q) rest

private theorem sum_map_flatMap (xs : List α) (f : α → List β) (w : β → Int) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem observe_product_expansion (w : Exponent → Int)
    (ds : List (List Poly)) (acc : Poly) :
    observe w ((ds.map sumPolys).foldl mul acc) =
      ((expandProducts acc ds).map (observe w)).sum := by
  induction ds generalizing acc with
  | nil => simp [expandProducts]
  | cons dom ds ih =>
    simp only [List.map_cons,List.foldl_cons,expandProducts]
    rw [observe_fold_mul,observe_mul_sum,sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro q _
    rw [← observe_fold_mul,ih]

private theorem fold_conditional (xs : List α) (test : α → Bool)
    (f : α → Poly) (acc : Poly) :
    xs.foldl (fun acc x => if test x then add acc (f x) else acc) acc =
      (xs.map fun x => if test x then f x else []).foldl add acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    cases h : test x <;> simp only [h,Bool.false_eq_true,ite_false,ite_true]
    · exact ih acc
    · exact ih (add acc (f x))

/-- Each element is exactly the contribution of one assignment used by
    clusterSum, including a zero contribution on failed localChecks. -/
def clusterContributions (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) : List Poly :=
  let u := 2*p.placement.k
  let vars := (List.range p.placement.variables.length).filter fun j =>
    p.placement.variables[j]![axis]! == color
  let rows := (List.range p.placement.predicates.length).filter fun i =>
    p.placement.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    p.placement.variables[i.edge.2]![axis]! == color
  (words vars.length).map fun bits =>
    let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
    if localChecks p eta gamma axis color assignment then
      let locals := rows.map fun i => clausePart p eta axis i selected assignment
      let rs := remotes.map fun (i,_) => linearPart p eta axis true i assignment
      product u (locals ++ rs)
    else []

theorem clusterSum_expansion (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) :
    clusterSum p eta gamma axis color selected =
      sumPolys (clusterContributions p eta gamma axis color selected) := by
  unfold clusterSum sumPolys clusterContributions
  exact fold_conditional _ _ _ _

/-- The exact scalar returned by contract is the owned coefficient sum
    over the Cartesian product of the actual local contributions.
    No global-assignment correspondence is assumed or claimed here. -/
theorem contract_cartesian (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : Mask) :
    let ds := (List.range p.placement.g).map fun color =>
      clusterContributions p eta gamma axis color (p.incidences.zip selection)
    contract p eta gamma axis cap selection =
      ((expandProducts (scalar (2*p.placement.k) 1) ds).map
        (ownedSum cap axis)).sum := by
  let ds := (List.range p.placement.g).map fun color =>
    clusterContributions p eta gamma axis color (p.incidences.zip selection)
  change contract p eta gamma axis cap selection =
    ((expandProducts (scalar (2*p.placement.k) 1) ds).map (ownedSum cap axis)).sum
  rw [contract_observe]
  have he : (List.range p.placement.g).map (fun color =>
      clusterSum p eta gamma axis color (p.incidences.zip selection)) =
      ds.map sumPolys := by
    unfold ds
    rw [List.map_map]
    apply List.map_congr_left
    intro color _
    exact clusterSum_expansion p eta gamma axis color (p.incidences.zip selection)
  rw [he,product,observe_product_expansion]
  congr 1
  apply List.map_congr_left
  intro q _
  exact (ownedSum_observe cap axis q).symm

#print axioms observe_sumPolys
#print axioms observe_mul_sum
#print axioms observe_fold_mul
#print axioms observe_product_expansion
#print axioms clusterSum_expansion
#print axioms contract_cartesian

end GIR.Counting
