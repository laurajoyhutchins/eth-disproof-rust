import GirGeographicCount

/-! The physical polynomial products refine ordinary scalar contraction
    at t=(1,...,1). The full coefficient-level refinement remains separate. -/
namespace GIR.Counting

def atOne (p : Poly) : Int := (p.map Prod.snd).sum

theorem insert_atOne (e : Exponent) (c : Int) (p : Poly) :
    atOne (insertTerm e c p) = c+atOne p := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insertTerm,atOne,h]
  | cons a p ih =>
    rcases a with ⟨f,v⟩
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0 <;> simp [insertTerm,atOne,hz] <;> omega
    · simp [insertTerm,atOne,h] at *
      rw [ih]
      omega

theorem add_atOne (p q : Poly) : atOne (add p q) = atOne p+atOne q := by
  unfold add
  induction q generalizing p with
  | nil => simp [atOne]
  | cons a q ih =>
    rcases a with ⟨e,c⟩
    simp only [List.foldl_cons,ih,insert_atOne]
    change c+atOne p+atOne q = atOne p+(c+atOne q)
    omega

theorem scalar_atOne (u : Nat) (z : Int) : atOne (scalar u z) = z := by
  rw [scalar,insert_atOne]
  simp [atOne]

private theorem mulRow_atOne (e : Exponent) (c : Int) (q acc : Poly) :
    atOne (q.foldl (fun a (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) =
      atOne acc+c*atOne q := by
  induction q generalizing acc with
  | nil => simp [atOne]
  | cons a q ih =>
    rcases a with ⟨f,v⟩
    simp only [List.foldl_cons,ih,insert_atOne]
    change c*v+atOne acc+c*atOne q = atOne acc+c*(v+atOne q)
    rw [Int.mul_add]
    omega

private theorem mulFold_atOne (p q acc : Poly) :
    atOne (p.foldl (fun a (e,c) => q.foldl
      (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) =
      atOne acc+atOne p*atOne q := by
  induction p generalizing acc with
  | nil => simp [atOne]
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    simp only [List.foldl_cons,ih,mulRow_atOne]
    change atOne acc+c*atOne q+atOne p*atOne q = atOne acc+(c+atOne p)*atOne q
    rw [Int.add_mul]
    omega

theorem mul_atOne (p q : Poly) : atOne (mul p q) = atOne p*atOne q := by
  unfold mul
  rw [mulFold_atOne]
  simp [atOne]

private theorem productFold_atOne (ps : List Poly) (acc : Poly) :
    atOne (ps.foldl mul acc) = atOne acc*(ps.map atOne).prod := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,mul_atOne,List.map_cons,List.prod_cons,Int.mul_assoc]

theorem product_atOne (u : Nat) (ps : List Poly) :
    atOne (product u ps) = (ps.map atOne).prod := by
  rw [product,productFold_atOne,scalar_atOne,Int.one_mul]

#print axioms insert_atOne
#print axioms add_atOne
#print axioms scalar_atOne
#print axioms mul_atOne
#print axioms product_atOne
end GIR.Counting
