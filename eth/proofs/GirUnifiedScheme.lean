import GirOccupiedCodec

/-! Functional scheme contract on the executable Prepared representation.
    Construction time and coefficient-level counting are separate. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

/-- Both branches select the same prepared objects as scheduledRun. -/
def scheduledPrepared (a b g n : Nat) (f : Formula) : Prepared :=
  let k := universalK (4*b)
  if n < paddingThreshold g k then directPrepared g k n f
  else prepare (place g k n (f.map (List.map Prod.fst))) (universalD a (4*b)) f

def scheduledCap (a b g n : Nat) : Nat :=
  if n < paddingThreshold g (universalK (4*b)) then 0 else 3*a*n/b

def schemeSlack (g k : Nat) : Nat := paddingThreshold g k + g^(2*k)

/-- This contract refers to the actual integer and Boolean runtime
    representations, with the graph-independent additive cluster slack. -/
structure PreparedSchemeValid (p : Prepared) (a b g k n C cap : Nat) : Prop where
  dimensions : p.placement.g = g ∧ p.placement.k = k
  balanced : ∀ axis < 2*k, ∀ color < g,
    p.placement.variables.countP (fun x => x[axis]! == color) ≤ n/g+C
  support : supportOK p cap = true
  geographic : ∀ i ∈ p.incidences, ∀ t ∈ i.terms, b*t.degree.sum ≤ a*(2*k)
  exactInteger : ∀ x : Nat → Int, ∀ i ∈ p.incidences,
    integerDecode p i (integerAdvice p x) x = x i.edge.2
  exactBoolean : ∀ x : Nat → Bool, ∀ axis, ∀ i ∈ p.incidences,
    atOne (linearPart p (preparedAdvice p x) axis false i x) +
      atOne (linearPart p (preparedAdvice p x) axis true i x) =
      (if x i.edge.2 then 1 else 0)
  adviceLocal : ∀ block ∈ p.blocks, ∀ axis < 2*k,
    ∃ l r : Nat, l < g ∧ r < g ∧
      ∀ (u : Mask) (x y : Nat → Int),
        (∀ j, p.placement.variables[j]![axis]! = l ∨
          p.placement.variables[j]![axis]! = r → x j = y j) →
        integerHint block u x = integerHint block u y
  codec : ∀ x : Nat → Bool, ∀ v ∈ preparedAdvice p x,
    (encodeHint k v).length = p.keys.length * packetWidth k ∧
    decodeHint k p.keys.length (encodeHint k v) = some v
  budget : ∀ x : Nat → Bool, b*(encodePreparedAdvice p x).length ≤ a*n

/-- The fixed rational parameter schedule has positive half-width. -/
theorem scheduled_k_pos (b : Nat) (hb : 0 < b) : 0 < universalK (4*b) := by
  unfold universalK
  apply Nat.mul_pos (by omega)
  apply Nat.mul_pos (by decide)
  apply Nat.mul_pos (by omega)
  apply Nat.mul_pos (by decide)
  omega

theorem direct_scheme (a b g k n : Nat) (f : Formula)
    (hg : 2 ≤ g) (hn : n ≤ paddingThreshold g k) :
    PreparedSchemeValid (directPrepared g k n f) a b g k n (schemeSlack g k) 0 := by
  constructor
  · exact ⟨rfl,rfl⟩
  · intro axis _ color _
    apply direct_cluster_bound
    exact Nat.le_trans hn (Nat.le_add_right _ _)
  · exact direct_support g k n f
  · intro i hi t ht
    obtain ⟨row,j,v,rfl⟩ := direct_incidence_origin g k n f i hi
    have he : t = ⟨j,1,List.replicate (2*k) 0⟩ := by simpa using ht
    subst t
    simp
  · intro x i hi
    exact direct_integer_recover g k n f i hi x
  · intro x axis i hi
    exact direct_recover g k n f i hi axis x
  · intro block hb axis _
    have he : block = [] := by simpa [directPrepared] using hb
    subst block
    exact ⟨0,0,by omega,by omega,by intros; rfl⟩
  · intro x v hv
    have he : v = [] := by simpa [direct_advice_actual] using hv
    refine ⟨?_,direct_advice_codec g k n f x v hv⟩
    rw [he,encodeHint_length]
    simp [directPrepared]
  · intro x
    rw [direct_packet_zero]
    simp

theorem large_scheme (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (hn : paddingThreshold g (universalK (4*b)) ≤ n) :
    PreparedSchemeValid
      (prepare (place g (universalK (4*b)) n (f.map (List.map Prod.fst)))
        (universalD a (4*b)) f)
      a b g (universalK (4*b)) n (schemeSlack g (universalK (4*b))) (3*a*n/b) := by
  let k := universalK (4*b)
  let d := universalD a (4*b)
  let rows := f.map (List.map Prod.fst)
  let p := place g k n rows
  let prep := prepare p d f
  have hk : 0 < k := scheduled_k_pos b (by omega)
  have h := universal_prepared_admission a b g n f ha hab hg hv hn
  change PreparedSchemeValid prep a b g k n (schemeSlack g k) (3*a*n/b)
  constructor
  · exact ⟨rfl,rfl⟩
  · intro axis haxis color hcolor
    have hh := variable_cluster_bound g (2*k) n axis color (by omega) haxis hcolor
    change ((List.range n).map (vertexColor g (2*k))).countP
      (fun x => x[axis]! == color) ≤ n/g+schemeSlack g k
    unfold schemeSlack
    omega
  · exact h.2.2.2
  · intro i hi t ht
    let par := parametersRun a (4*b) ha (by omega)
    have hh := (prepared_term_support par g n f hg hk hv i hi t ht).2.1
    change (4*b)*t.degree.sum ≤ a*(2*k) at hh
    have hle : b*t.degree.sum ≤ (4*b)*t.degree.sum :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans hle hh
  · intro x
    exact prepare_integer_recover g k n d f (by omega) hv x
  · intro x axis
    exact prepare_recover g k n d f (by omega) hv axis x
  · intro block hb axis haxis
    exact integerHint_two_local g k n rows hg hk hv block hb axis haxis
  · intro x
    exact place_preparedAdvice_codec g k n d f (by omega) hv x
  · intro x
    exact place_advice_packet_budget a b g k n d f x h.2.2.1

/-- A single constructive functional contract for all valid finite inputs.
    The parameter-dependent constant is independent of the graph. -/
theorem scheduled_scheme (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    PreparedSchemeValid (scheduledPrepared a b g n f) a b g (universalK (4*b)) n
      (schemeSlack g (universalK (4*b))) (scheduledCap a b g n) := by
  by_cases h : n < paddingThreshold g (universalK (4*b))
  · simpa [scheduledPrepared,scheduledCap,h] using
      direct_scheme a b g (universalK (4*b)) n f hg (Nat.le_of_lt h)
  · simpa [scheduledPrepared,scheduledCap,h] using
      large_scheme a b g n f ha hab hg hv (Nat.le_of_not_gt h)

#print axioms scheduled_k_pos
#print axioms direct_scheme
#print axioms large_scheme
#print axioms scheduled_scheme

end GIR.Counting
