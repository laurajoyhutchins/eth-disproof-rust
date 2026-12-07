import GirSchemeCorrespondence

/-! Observational coefficient semantics of the actual sparse polynomial
    representation. Equality means equality of coefficients, not list order. -/
namespace GIR.Counting

/-- Evaluate an arbitrary integer-linear functional on the stored coefficients. -/
def observe (w : Exponent → Int) (p : Poly) : Int :=
  (p.map fun (e,c) => c*w e).sum

def coeff (p : Poly) (e : Exponent) : Int :=
  observe (fun f => if f = e then 1 else 0) p

def PolyEq (p q : Poly) : Prop := ∀ w, observe w p = observe w q

theorem observe_insert (w : Exponent → Int) (e : Exponent) (c : Int) (p : Poly) :
    observe w (insertTerm e c p) = c*w e + observe w p := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insertTerm,observe,h]
  | cons a p ih =>
    rcases a with ⟨f,v⟩
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0
      · have hm := congrArg (fun z : Int => z*w e) hz
        rw [Int.add_mul,Int.zero_mul] at hm
        simp [insertTerm,observe,hz]
        omega
      · simp [insertTerm,observe,hz,Int.add_mul]
        omega
    · simp [insertTerm,observe,h] at *
      rw [ih]
      omega

theorem observe_add (w : Exponent → Int) (p q : Poly) :
    observe w (add p q) = observe w p + observe w q := by
  unfold add
  induction q generalizing p with
  | nil => simp [observe]
  | cons a q ih =>
    rcases a with ⟨e,c⟩
    simp only [List.foldl_cons,ih,observe_insert]
    change c*w e+observe w p+observe w q = observe w p+(c*w e+observe w q)
    omega

theorem observe_neg (w : Exponent → Int) (p : Poly) :
    observe w (neg p) = -observe w p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    change (-c)*w e + observe w (neg p) = -(c*w e + observe w p)
    rw [ih,Int.neg_mul]
    omega

theorem observe_scalar (w : Exponent → Int) (u : Nat) (z : Int) :
    observe w (scalar u z) = z*w (List.replicate u 0) := by
  rw [scalar,observe_insert]
  simp [observe]

private theorem observe_mulRow (w : Exponent → Int) (e : Exponent)
    (c : Int) (q acc : Poly) :
    observe w (q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) =
      observe w acc + c*observe (fun f => w (List.zipWith (·+·) e f)) q := by
  induction q generalizing acc with
  | nil => simp [observe]
  | cons a q ih =>
    rcases a with ⟨f,v⟩
    simp only [List.foldl_cons,ih,observe_insert]
    change (c*v)*w (List.zipWith (·+·) e f)+observe w acc+
      c*observe (fun f => w (List.zipWith (·+·) e f)) q =
        observe w acc+c*(v*w (List.zipWith (·+·) e f)+
          observe (fun f => w (List.zipWith (·+·) e f)) q)
    rw [Int.mul_add,Int.mul_assoc]
    omega

private theorem observe_mulFold (w : Exponent → Int) (p q acc : Poly) :
    observe w (p.foldl (fun a (e,c) => q.foldl
      (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) =
      observe w acc + observe (fun e => observe
        (fun f => w (List.zipWith (·+·) e f)) q) p := by
  induction p generalizing acc with
  | nil => simp [observe]
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    simp only [List.foldl_cons,ih,observe_mulRow]
    change observe w acc+c*observe (fun f => w (List.zipWith (·+·) e f)) q+
      observe (fun e => observe (fun f => w (List.zipWith (·+·) e f)) q) p =
        observe w acc+(c*observe (fun f => w (List.zipWith (·+·) e f)) q+
          observe (fun e => observe (fun f => w (List.zipWith (·+·) e f)) q) p)
    omega

/-- The actual multiply implements coefficient convolution for every
    test functional, even when terms cancel or input keys are repeated. -/
theorem observe_mul (w : Exponent → Int) (p q : Poly) :
    observe w (mul p q) =
      observe (fun e => observe (fun f => w (List.zipWith (·+·) e f)) q) p := by
  unfold mul
  rw [observe_mulFold]
  simp [observe]

theorem coeff_mul (p q : Poly) (e : Exponent) :
    coeff (mul p q) e =
      (p.map fun (f,c) => c*((q.map fun (h,v) =>
        v*(if List.zipWith (·+·) f h = e then 1 else 0)).sum)).sum := by
  unfold coeff
  rw [observe_mul]
  rfl

theorem polyEq_refl (p : Poly) : PolyEq p p := fun _ => rfl
theorem polyEq_symm {p q : Poly} (h : PolyEq p q) : PolyEq q p := fun w => (h w).symm
theorem polyEq_trans {p q r : Poly} (h : PolyEq p q) (h' : PolyEq q r) :
    PolyEq p r := fun w => (h w).trans (h' w)

theorem polyEq_coeff {p q : Poly} (h : PolyEq p q) (e : Exponent) :
    coeff p e = coeff q e := h _

theorem observe_congr (p : Poly) (f g : Exponent → Int) (h : ∀ e, f e = g e) :
    observe f p = observe g p := by
  unfold observe
  congr 1
  apply List.map_congr_left
  intro t _
  rw [h]

theorem observe_weight_add (p : Poly) (f g : Exponent → Int) :
    observe (fun e => f e+g e) p = observe f p+observe g p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change c*(f e+g e)+observe (fun e => f e+g e) p =
      c*f e+observe f p+(c*g e+observe g p)
    rw [Int.mul_add,ih]
    omega

theorem observe_weight_mul (p : Poly) (f : Exponent → Int) (c : Int) :
    observe (fun e => c*f e) p = c*observe f p := by
  induction p with
  | nil => simp [observe]
  | cons t p ih =>
    rcases t with ⟨e,v⟩
    change v*(c*f e)+observe (fun e => c*f e) p =
      c*(v*f e+observe f p)
    rw [ih,Int.mul_add]
    have he : v*(c*f e) = c*(v*f e) := by ac_rfl
    rw [he]

theorem polyEq_add {p q r s : Poly} (h : PolyEq p q) (h' : PolyEq r s) :
    PolyEq (add p r) (add q s) := by
  intro w
  rw [observe_add,observe_add,h w,h' w]

theorem polyEq_mul {p q r s : Poly} (h : PolyEq p q) (h' : PolyEq r s) :
    PolyEq (mul p r) (mul q s) := by
  intro w
  rw [observe_mul,observe_mul,h]
  apply observe_congr
  intro e
  exact h' _

theorem polyEq_add_comm (p q : Poly) : PolyEq (add p q) (add q p) := by
  intro w
  simp only [observe_add,Int.add_comm]

theorem polyEq_add_assoc (p q r : Poly) :
    PolyEq (add (add p q) r) (add p (add q r)) := by
  intro w
  simp only [observe_add,Int.add_assoc]

theorem polyEq_mul_add (p q r : Poly) :
    PolyEq (mul p (add q r)) (add (mul p q) (mul p r)) := by
  intro w
  simp only [observe_mul,observe_add]
  exact observe_weight_add _ _ _

theorem polyEq_add_mul (p q r : Poly) :
    PolyEq (mul (add p q) r) (add (mul p r) (mul q r)) := by
  intro w
  simp only [observe_mul,observe_add]

private theorem zip_add_comm (e f : Exponent) :
    List.zipWith (·+·) e f = List.zipWith (·+·) f e := by
  induction e generalizing f with
  | nil => cases f <;> rfl
  | cons a e ih => cases f <;> simp [ih,Nat.add_comm]

private theorem zip_add_assoc (e f h : Exponent) :
    List.zipWith (·+·) (List.zipWith (·+·) e f) h =
      List.zipWith (·+·) e (List.zipWith (·+·) f h) := by
  induction e generalizing f h with
  | nil => cases f <;> cases h <;> rfl
  | cons a e ih => cases f <;> cases h <;> simp [ih,Nat.add_assoc]

/-- Fubini for the exact signed coefficient sums. -/
theorem observe_swap (p q : Poly) (w : Exponent → Exponent → Int) :
    observe (fun e => observe (w e) q) p =
      observe (fun f => observe (fun e => w e f) p) q := by
  induction p with
  | nil =>
    induction q with
    | nil => rfl
    | cons t q ih => simp [observe] at * <;> omega
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change c*observe (w e) q+observe (fun e => observe (w e) q) p =
      observe (fun f => c*w e f+observe (fun e => w e f) p) q
    rw [observe_weight_add,observe_weight_mul,ih]

theorem polyEq_mul_comm (p q : Poly) : PolyEq (mul p q) (mul q p) := by
  intro w
  rw [observe_mul,observe_mul,observe_swap]
  apply observe_congr
  intro f
  apply observe_congr
  intro e
  rw [zip_add_comm]

theorem polyEq_mul_assoc (p q r : Poly) :
    PolyEq (mul (mul p q) r) (mul p (mul q r)) := by
  intro w
  simp only [observe_mul]
  apply observe_congr
  intro e
  apply observe_congr
  intro f
  apply observe_congr
  intro h
  rw [zip_add_assoc]

/-- The exact contract reduction is a linear functional of the product;
    its value is invariant under coefficient-preserving rewrites. -/
def ownedSum (cap axis : Nat) (p : Poly) : Int :=
  ((p.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum

theorem ownedSum_observe (cap axis : Nat) (p : Poly) :
    ownedSum cap axis p = observe (fun e => if owner cap e == some axis then 1 else 0) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    by_cases h : (owner cap e == some axis) = true <;>
      simp [ownedSum,observe,h] at * <;> omega

theorem ownedSum_congr (cap axis : Nat) {p q : Poly} (h : PolyEq p q) :
    ownedSum cap axis p = ownedSum cap axis q := by
  rw [ownedSum_observe,ownedSum_observe]
  exact h _

theorem contract_observe (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : GIR.RobustRetrieval.Mask) :
    contract p eta gamma axis cap selection =
      observe (fun e => if owner cap e == some axis then 1 else 0)
        (product (2*p.placement.k) ((List.range p.placement.g).map fun color =>
          clusterSum p eta gamma axis color (p.incidences.zip selection))) :=
  ownedSum_observe _ _ _

#print axioms observe_insert
#print axioms observe_add
#print axioms observe_neg
#print axioms observe_scalar
#print axioms observe_mul
#print axioms coeff_mul
#print axioms polyEq_add
#print axioms polyEq_mul
#print axioms polyEq_mul_add
#print axioms polyEq_add_mul
#print axioms polyEq_mul_comm
#print axioms polyEq_mul_assoc
#print axioms ownedSum_congr
#print axioms contract_observe

end GIR.Counting
