import CarlitzTerminal

/-! The reduced Carlitz gauge sum. Work in x = 1/θ and clear one common
power of x. A polynomial in y of degree b is represented by its b+1
coefficient polynomials in x, in descending order of powers of y. -/

namespace MZV.Carlitz.Analytic
open Thakur CutoffRing

variable {K : Type u} [CutoffRing K]
local instance : Std.Associative (fun a b : Series K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a*b) := ⟨mul_comm⟩

private theorem one_mul (x : K) : 1*x=x := (mul_comm _ _).trans (mul_one _)
theorem one_mulS (x : Series K) : 1*x=x := (mul_comm _ _).trans (mul_one _)

def X (k : Nat) : Series K := monomial k 1

theorem Xcoeff (k n : Nat) (F : Series K) :
    (X k*F).coeff n = if k≤n then F.coeff (n-k) else 0 := by
  simp [X,monomial_mul_coeff,one_mul]

private theorem X_zero : X (K:=K) 0=1 := rfl

theorem mono_mul (k l : Nat) (a b : K) :
    monomial k a * monomial l b = monomial (k+l) (a*b) := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  by_cases hk : k≤n
  · rw [if_pos hk]
    by_cases he : n=k+l
    · simp [monomial,he,Nat.add_sub_cancel_left]
    · simp [monomial,he,show n-k ≠ l by omega,mul_zero]
  · simp [monomial,hk,show n ≠ k+l by omega]

theorem X_add (k l : Nat) : X (K:=K) (k+l)=X k*X l := by
  simp [X,mono_mul,mul_one]

private theorem negneg : (-1:K)*(-1)=1 := by
  have h : (-1:K)*(-1)+(-1)=0 := by
    calc
      _ = (-1:K)*(-1) + (-1)*1 := by rw [mul_one]
      _ = _ := by rw [←mul_add,add_comm (-1:K) 1,add_neg,mul_zero]
  have h' := congrArg (fun x : K => x+1) h
  simpa only [add_assoc,add_comm (-1:K) 1,add_neg,add_zero,zero_add] using h'

private def sign : Series K := monomial 0 (-1:K)

private theorem signs : (sign:Series K)*sign=1 := by
  simp [sign,mono_mul,negneg]; rfl

/-- The normalized polynomial factor of θ−θ^Q, and its inverse. -/
def nodePoly (Q : Nat) : Series K := sign * denominator (nodeDenominator Q)
def nodeUnit (Q : Nat) : Series K := sign * ⟨inverseCoeff (nodeDenominator Q)⟩

theorem node_cancel (Q : Nat) : nodePoly (K:=K) Q * nodeUnit Q=1 := by
  calc
    _ = ((sign:Series K)*sign) *
        (denominator (nodeDenominator Q)*(⟨inverseCoeff (nodeDenominator Q)⟩ : Series K)) := by
          unfold nodePoly nodeUnit; ac_rfl
    _ = 1 := by rw [signs,denominator_mul_inverse,mul_one]

private theorem node_split (Q : Nat) : nodeInverse (K:=K) Q = X Q*nodeUnit Q := by
  rw [nodeInverse_factored,nodeUnit,←mul_assoc]
  unfold X sign
  rw [mono_mul,Nat.add_zero,one_mul]

def unit (q : Nat) : Nat → Series K
  | 0 => 1
  | n+1 => nodeUnit (q^(n+1))*unit q n

def poly (q : Nat) : Nat → Series K
  | 0 => 1
  | n+1 => nodePoly (q^(n+1))*poly q n

theorem poly_unit (q n : Nat) : poly (K:=K) q n * unit q n=1 := by
  induction n with
  | zero => exact mul_one _
  | succ n ih =>
    calc
      _ = (nodePoly (q^(n+1))*nodeUnit (q^(n+1)))*(poly q n*unit q n) := by
        change (nodePoly _*poly _ n)*(nodeUnit _*unit _ n)=_
        ac_rfl
      _ = _ := by rw [node_cancel,ih,mul_one]

theorem invEll_split (q n : Nat) : invEll (K:=K) q n=X (ellDegree q n)*unit q n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => rw [invEll,node_split,ih,ellDegree,X_add,unit]; ac_rfl

theorem pow_product (F G : Series K) (w : Nat) :
    seriesPow (F*G) w = seriesPow F w * seriesPow G w := by
  induction w with
  | zero => exact (mul_one _).symm
  | succ w ih =>
    simp only [seriesPow,ih]
    ac_rfl

theorem pow_one (w : Nat) : seriesPow (1:Series K) w=1 := by
  induction w with
  | zero => rfl
  | succ w ih => rw [seriesPow,ih,mul_one]

theorem X_pow (k w : Nat) : seriesPow (X (K:=K) k) w=X (w*k) := by
  induction w with
  | zero => simp [seriesPow,X_zero]
  | succ w ih => rw [seriesPow,ih,Nat.succ_mul,Nat.add_comm,X_add]

theorem degreeFactor_split (q n w : Nat) :
    degreeFactor (K:=K) q n w=X (w*ellDegree q n)*seriesPow (unit q n) w := by
  rw [degreeFactor,invEll_split,pow_product,X_pow]

/-- Upper bound for the ordinary polynomial degree in x. -/
def Bounded (F : Series K) (m : Nat) : Prop := ∀ n, m<n → F.coeff n=0

private theorem bounded_zero (m : Nat) : Bounded (0:Series K) m := by intro n hn; rfl
theorem bounded_X (k : Nat) : Bounded (X (K:=K) k) k := by
  intro n hn; exact if_neg (by omega)

private theorem bounded_mono {F : Series K} {i j : Nat} (hf : Bounded F i) (hij : i≤j) :
    Bounded F j := fun n hn => hf n (by omega)

theorem bounded_add {F G : Series K} {m : Nat} (hf : Bounded F m) (hg : Bounded G m) :
    Bounded (F+G) m := by
  intro n hn
  change F.coeff n+G.coeff n=0
  rw [hf _ hn,hg _ hn,add_zero]

theorem bounded_mul {F G : Series K} {i j : Nat} (hf : Bounded F i) (hg : Bounded G j) :
    Bounded (F*G) (i+j) := by
  intro n hn
  have z (m : Nat) (f : Fin m → K) (h : ∀ i, f i=0) : sumBelow m f=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sumBelow,h,ih _ (fun i => h i.succ),add_zero]
  apply z
  intro t
  by_cases h : i<t.val
  · rw [hf _ h,zero_mul]
  · rw [hg _ (by omega),mul_zero]

theorem bounded_pow {F : Series K} {i : Nat} (hf : Bounded F i) (w : Nat) :
    Bounded (seriesPow F w) (w*i) := by
  induction w with
  | zero => simpa only [Nat.zero_mul] using bounded_X (K:=K) 0
  | succ w ih =>
    rw [seriesPow,Nat.succ_mul,Nat.add_comm]
    exact bounded_mul hf ih

private theorem node_bounded {Q : Nat} (hQ : 2≤Q) : Bounded (nodePoly (K:=K) Q) Q := by
  unfold nodePoly
  have hs : Bounded (sign:Series K) 0 := by intro n hn; exact if_neg (by omega)
  have hd : Bounded (denominator (nodeDenominator Q) : Series K) Q := by
    rw [nodeDenominator_eq hQ]
    apply bounded_add (bounded_mono (bounded_X 0) (Nat.zero_le Q))
    intro n hn
    exact if_neg (by omega)
  simpa only [Nat.zero_add] using bounded_mul hs hd


/-- Horner value C₀+x^Q C₁+…+x^(Qb) C_b. The coefficient C₀ corresponds
to the highest y-power. -/
def horner (Q : Nat) : Nat → (Nat → Series K) → Series K
  | 0, C => C 0
  | b+1, C => C 0+X Q*horner Q b (fun j => C (j+1))

private theorem horner_bounded (Q b m : Nat) (C : Nat → Series K)
    (h : ∀ i, i≤b → Bounded (C i) m) : Bounded (horner Q b C) (m+b*Q) := by
  induction b generalizing C with
  | zero => simpa [horner] using h 0 (by omega)
  | succ b ih =>
    apply bounded_add (bounded_mono (h 0 (by omega)) (by omega))
    have hu := ih (fun j => C (j+1)) (fun j hj => h (j+1) (by omega))
    simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      bounded_mul (bounded_X Q) hu

theorem X_injective (Q : Nat) {F : Series K} (h : X Q*F=0) : F=0 := by
  apply Series.ext
  funext n
  have e := congrArg (fun S : Series K => S.coeff (Q+n)) h
  simpa [Xcoeff,Nat.add_sub_cancel_left] using e

private theorem horner_injective {Q b m : Nat} (hQ : m<Q) (C : Nat → Series K)
    (hc : ∀ i, i≤b → Bounded (C i) m) (hzero : horner Q b C=0) :
    ∀ i, i≤b → C i=0 := by
  induction b generalizing C with
  | zero => intro i hi; simpa [show i=0 by omega] using hzero
  | succ b ih =>
    have h0 : C 0=0 := by
      apply Series.ext
      funext n
      by_cases hl : m<n
      · exact hc 0 (by omega) n hl
      · have e := congrArg (fun S : Series K => S.coeff n) hzero
        change (C 0).coeff n+(X Q*horner Q b (fun j => C (j+1))).coeff n=0 at e
        simpa [Xcoeff,show ¬Q≤n by omega,add_zero] using e
    change C 0+X Q*horner Q b (fun j => C (j+1))=0 at hzero
    rw [h0,zero_add] at hzero
    have hu := ih _ (fun j hj => hc (j+1) (by omega)) (X_injective Q hzero)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact hu i (by omega)

private theorem pow_grows {q : Nat} (hq : 1<q) (n : Nat) : n<q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left (q^n) (show 2≤q by omega)
    rw [Nat.pow_succ]
    omega

private theorem ell_dom {q n N : Nat} (hq : 1<q) (h : N<n) :
    ellDegree q N+q^n ≤ ellDegree q n := by
  cases n with
  | zero => omega
  | succ n =>
    have hs : ellDegree q N ≤ ellDegree q n := by
      by_cases e : N=n
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (ellDegree_lt (by omega) (by omega))
    rw [ellDegree]
    omega

def offset (q w b n : Nat) := b+w*ellDegree q n-b*q^n

theorem offset_eq {q w b : Nat} (hq : 1<q) (hb : b<w) (n : Nat) :
    offset q w b n + b*q^n = b + w*ellDegree q n := by
  cases n with
  | zero => simp [offset,ellDegree]
  | succ n =>
    have he := ell_dom hq (N:=0) (n:=n+1) (by omega)
    simp only [ellDegree,Nat.zero_add] at he
    have h := Nat.mul_le_mul (Nat.le_of_lt hb) he
    unfold offset
    rw [ellDegree]
    omega

theorem offset_gap {q w b m N n : Nat} (hq : 1<q) (hb : b<w)
    (hN : m≤N) (hn : N<n) : m+b+w*ellDegree q N<offset q w b n := by
  have he := Nat.mul_le_mul_left w (ell_dom hq hn)
  rw [Nat.mul_add] at he
  have hd := Nat.mul_le_mul_right (q^n) (show b+1 ≤ w by omega)
  rw [Nat.succ_mul] at hd
  have hq' := pow_grows hq n
  have ho := offset_eq hq hb n
  omega

/-- The nth summand after the common x-shift, with polynomial denominators
cleared. It corresponds to x^(m+b) ℓ_n^(-w) F(θ^(q^n)) multiplied by the
w-th power of the unit polynomial in the n-th Carlitz denominator. -/
def numerator (q w b n : Nat) (C : Nat → Series K) : Series K :=
  X (offset q w b n)*horner (q^n) b C

def summand (q w b n : Nat) (C : Nat → Series K) : Series K :=
  seriesPow (unit q n) w*numerator q w b n C

/-- This denominator-free identity pins each summand to the original
Carlitz factor ℓ_n^(-w). -/
theorem summand_identity {q w b : Nat} (hq : 1<q) (hb : b<w) (n : Nat) (C : Nat → Series K) :
    X (b*q^n)*summand q w b n C = X b*degreeFactor q n w*horner (q^n) b C := by
  rw [degreeFactor_split]
  have hx : X (K:=K) (b*q^n)*X (offset q w b n)=X b*X (w*ellDegree q n) := by
    rw [←X_add,←X_add,Nat.add_comm (b*q^n),offset_eq hq hb]
  unfold summand numerator
  calc
    _ = (X (b*q^n)*X (offset q w b n))*
        (seriesPow (unit q n) w*horner (q^n) b C) := by ac_rfl
    _ = _ := by rw [hx]; ac_rfl

private theorem numerator_bounded {q w b : Nat} (hq : 1<q) (hb : b<w) (n m : Nat)
    (C : Nat → Series K) (hc : ∀ i, i≤b → Bounded (C i) m) :
    Bounded (numerator q w b n C) (m+b+w*ellDegree q n) := by
  have h := bounded_mul (bounded_X (offset q w b n)) (horner_bounded (q^n) b m C hc)
  have e := offset_eq hq hb n
  simpa only [show offset q w b n+(m+b*q^n)=m+b+w*ellDegree q n by omega] using h

theorem summand_low {q w b n j : Nat} (h : j<offset q w b n) (C : Nat → Series K) :
    (summand q w b n C).coeff j=0 := by
  have e : summand q w b n C=
      X (offset q w b n)*(seriesPow (unit q n) w*horner (q^n) b C) := by
    unfold summand numerator; ac_rfl
  rw [e,Xcoeff,if_neg (by omega)]

private theorem clear_summand (q w b n : Nat) (C : Nat → Series K) :
    seriesPow (poly q n) w*summand q w b n C = numerator q w b n C := by
  rw [summand,←mul_assoc,←pow_product,poly_unit,pow_one,one_mulS]

def finiteSum (q w b N : Nat) (C : Nat → Series K) : Series K :=
  degreeSum (fun n => summand q w b n C) (N+1)

/-- The coefficientwise limit of the reduced single gauge sum. -/
def gaugeSum (q w b : Nat) (C : Nat → Series K) : Series K :=
  ⟨fun n => (finiteSum q w b n C).coeff n⟩

private theorem cleared_bounded {q w b : Nat} (hq : 1<q) (hb : b<w) (C : Nat → Series K)
    (m : Nat) (hc : ∀ i, i≤b → Bounded (C i) m) (N : Nat) :
    Bounded (seriesPow (poly q N) w*finiteSum q w b N C) (m+b+w*ellDegree q N) := by
  induction N with
  | zero =>
    change Bounded (seriesPow (poly q 0) w*(0+summand q w b 0 C)) _
    rw [zero_add,clear_summand]
    exact numerator_bounded hq hb 0 m C hc
  | succ N ih =>
    change Bounded (seriesPow (poly q (N+1)) w*(finiteSum q w b N C + summand q w b (N+1) C)) _
    rw [mul_add,clear_summand]
    apply bounded_add _ (numerator_bounded hq hb (N+1) m C hc)
    rw [poly,pow_product,mul_assoc]
    have hQ := pow_grows hq (N+1)
    have h := bounded_mul (bounded_pow (node_bounded (K:=K) (by omega : 2≤q^(N+1))) w) ih
    rw [ellDegree,Nat.mul_add]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


theorem extend_sum (q w b : Nat) (C : Nat → Series K) {j N T : Nat}
    (hNT : N≤T) (hz : ∀ t, N<t → (summand q w b t C).coeff j=0) :
    (finiteSum q w b T C).coeff j=(finiteSum q w b N C).coeff j := by
  induction T with
  | zero => rw [show N=0 by omega]
  | succ T ih =>
    by_cases eq : N=T+1
    · rw [eq]
    · change (finiteSum q w b T C).coeff j+(summand q w b (T+1) C).coeff j=_
      rw [hz _ (by omega),add_zero,ih (by omega)]

private theorem stabilized {q w b m N : Nat} (hq : 1<q) (hb : b<w) (C : Nat → Series K)
    (hN : m≤N) (j : Nat) (hj : j≤m+b+w*ellDegree q N) :
    (finiteSum q w b N C).coeff j=(gaugeSum q w b C).coeff j := by
  let T := max j N
  have h1 := extend_sum q w b C (j:=j) (N:=N) (T:=T) (Nat.le_max_right ..)
    (fun t ht => summand_low (Nat.lt_of_le_of_lt hj (offset_gap hq hb hN ht)) C)
  have h2 := extend_sum q w b C (j:=j) (N:=j) (T:=T) (Nat.le_max_left ..) (by
    intro t ht
    have h := offset_gap (b:=b) (w:=w) hq hb (m:=j) (N:=j) (by omega) ht
    exact summand_low (by omega) C)
  exact h1.symm.trans h2

private theorem finite_zero {q w b m : Nat} (hq : 1<q) (hb : b<w) (C : Nat → Series K)
    (hc : ∀ i, i≤b → Bounded (C i) m) (hz : gaugeSum q w b C=0) (N : Nat) (hN : m≤N) :
    finiteSum q w b N C=0 := by
  have h : seriesPow (poly q N) w*finiteSum q w b N C=0 := by
    apply Series.ext
    funext j
    by_cases hj : j≤m+b+w*ellDegree q N
    · rw [mul_comm]
      apply mul_coeff_zero_of_left
      intro i hi
      rw [stabilized hq hb C hN i (by omega),hz]
      rfl
    · exact cleared_bounded hq hb C m hc N _ (by omega)
  have hu := congrArg (fun F : Series K => seriesPow (unit q N) w*F) h
  change seriesPow (unit q N) w*(seriesPow (poly q N) w*finiteSum q w b N C)=
    seriesPow (unit q N) w*0 at hu
  rw [←mul_assoc,←pow_product,mul_comm (unit q N),poly_unit,pow_one,one_mulS,mul_zero] at hu
  exact hu

/-- Reduced gauge injectivity. For an arbitrary coefficient ring, a
polynomial F of y-degree b<w with bounded polynomial coefficients in θ
cannot have zero normalized Carlitz sum unless all its coefficients vanish.
Clearing common denominators and applying a common x-shift is built into
the coefficient presentation. -/
theorem reduced_gauge_injective {q w b m : Nat} (hq : 1<q) (hb : b<w)
    (C : Nat → Series K) (hc : ∀ i, i≤b → Bounded (C i) m)
    (hz : gaugeSum q w b C=0) : ∀ i, i≤b → C i=0 := by
  have h0 := finite_zero hq hb C hc hz m (Nat.le_refl _)
  have h1 := finite_zero hq hb C hc hz (m+1) (by omega)
  change finiteSum q w b m C+summand q w b (m+1) C=0 at h1
  rw [h0,zero_add] at h1
  have he := clear_summand q w b (m+1) C
  rw [h1,mul_zero] at he
  exact horner_injective (by have := pow_grows hq (m+1); omega) C hc (X_injective _ he.symm)


theorem ell_geom {q : Nat} (hq : 1<q) (n : Nat) :
    q+(q-1)*ellDegree q n=q^(n+1) := by
  induction n with
  | zero => simp [ellDegree]
  | succ n ih =>
    rw [ellDegree,Nat.mul_add,show q+((q-1)*q^(n+1)+(q-1)*ellDegree q n)=
      (q-1)*q^(n+1)+(q+(q-1)*ellDegree q n) by omega,ih]
    have he := Nat.add_mul (q-1) 1 (q^(n+1))
    rw [show q-1+1=q by omega,Nat.one_mul] at he
    rw [←he,Nat.pow_succ q (n+1),Nat.mul_comm]

/-- x^(m+qk) ℓ_n^(-w)g(y_(n+1)), with g of degree k and coefficients
represented after clearing x^m. The term indexed 0 is the left telescoping
boundary. -/
def endpoint (q w k : Nat) (C : Nat → Series K) : Nat → Series K
  | 0 => 0
  | n+1 => X ((w-(q-1)*k)*ellDegree q n) *
      (seriesPow (unit q n) w * horner (q^(n+1)) k C)

private theorem endpoint_identity {q w k : Nat} (hq : 1<q) (hw : (q-1)*k≤w)
    (C : Nat → Series K) (n : Nat) :
    X (k*q^(n+1))*endpoint q w k C (n+1) =
      X (q*k)*degreeFactor q n w*horner (q^(n+1)) k C := by
  have e : k*q^(n+1)+((w-(q-1)*k)*ellDegree q n)=q*k+w*ellDegree q n := by
    have ha := Nat.mul_add k q ((q-1)*ellDegree q n)
    rw [ell_geom hq n] at ha
    have hc : k*((q-1)*ellDegree q n)=((q-1)*k)*ellDegree q n := by ac_rfl
    rw [hc,Nat.mul_comm k q] at ha
    have hd := Nat.add_mul (w-(q-1)*k) ((q-1)*k) (ellDegree q n)
    rw [Nat.sub_add_cancel hw] at hd
    omega
  rw [endpoint,←mul_assoc,←X_add,e,X_add,degreeFactor_split]
  ac_rfl

/-- x^Q(θ−θ^Q) = x^(Q−1)−1, valid also at the exceptional node Q=1. -/
def atNode (Q : Nat) : Series K := X (Q-1)-1

theorem sub_commute {R : Type u} [CutoffRing R] (a b z : R) :
    z*(a-b)=z*a-z*b := by
  have sub_add (x y : R) : x-y+y=x := by
    rw [sub_eq_add_neg,add_assoc,add_comm (-y) y,add_neg,add_zero]
  have cancel {x y t : R} (h : x+t=y+t) : x=y := by
    simpa only [add_assoc,add_neg,add_zero] using congrArg (fun a : R => a+-t) h
  apply cancel (t:=z*b)
  rw [←mul_add,sub_add,sub_add]

private theorem atNode_one : atNode (K:=K) 1=0 := by
  change (1:Series K)-1=0
  rw [sub_eq_add_neg,add_neg]

theorem atNode_eq {Q : Nat} (hQ : 2≤Q) : atNode (K:=K) Q=nodePoly Q := by
  rw [atNode,nodePoly,nodeDenominator_eq hQ,mul_add,mul_one,sub_eq_add_neg]
  have hm : (sign:Series K)*monomial (Q-1) (-1)=X (Q-1) := by
    rw [sign,mono_mul,Nat.zero_add,negneg]; rfl
  have hs : (sign:Series K)= -1 := by
    apply Series.ext; funext n
    cases n with
    | zero => rfl
    | succ n =>
      change (0:K) = -0
      have h := add_neg (0:K)
      simpa only [zero_add] using h.symm
  rw [hm,hs,add_comm]

private theorem zero_pow_pos {w : Nat} (hw : 0<w) : seriesPow (0:Series K) w=0 := by
  cases w with
  | zero => omega
  | succ w => rw [seriesPow,zero_mul]

private theorem node_step {q : Nat} (hq : 1<q) (n w : Nat) :
    seriesPow (atNode (q^(n+1))) w*degreeFactor (K:=K) q (n+1) w =
      X (w*q^(n+1))*degreeFactor q n w := by
  rw [degreeFactor,invEll,←pow_product,←mul_assoc,node_split]
  have h : atNode (q^(n+1))* (X (q^(n+1))*nodeUnit (K:=K) (q^(n+1)))=X (q^(n+1)) := by
    rw [atNode_eq (by have := pow_grows hq (n+1); omega)]
    calc
      _ = X (q^(n+1))*(nodePoly (q^(n+1))*nodeUnit (q^(n+1))) := by ac_rfl
      _ = _ := by rw [node_cancel,mul_one]
  rw [h,pow_product,X_pow]
  rfl

/-- Actual normalized action of g(y) ↦ g(y^q)−(θ−y)^w g(y) on the two
adjacent Horner evaluations. The displayed common shift clears all negative
powers at the n-th node. -/
theorem coboundary_identity {q w k : Nat} (hq : 1<q) (hw : (q-1)*k≤w)
    (hwpos : 0<w) (C : Nat → Series K) (n : Nat) :
    X ((w+k)*q^n+k*q^(n+1))*(endpoint q w k C (n+1)-endpoint q w k C n) =
    (X (q*k)*degreeFactor q n w)*
      (X ((w+k)*q^n)*horner (q^(n+1)) k C -
        (X (k*q^(n+1))*seriesPow (atNode (q^n)) w)*horner (q^n) k C) := by
  rw [sub_commute,sub_commute]
  congr 1
  · rw [X_add,mul_assoc,endpoint_identity hq hw]; ac_rfl
  · cases n with
    | zero => rw [endpoint,mul_zero,Nat.pow_zero,atNode_one,zero_pow_pos hwpos,mul_zero,zero_mul,mul_zero]
    | succ n =>
      rw [X_add,Nat.add_mul,X_add]
      have h := endpoint_identity hq hw C n
      calc
        _ = (X (k*q^(n+1+1))*X (w*q^(n+1)))*(X (k*q^(n+1))*endpoint q w k C (n+1)) := by ac_rfl
        _ = (X (q*k)*X (k*q^(n+1+1)))*(X (w*q^(n+1))*degreeFactor q n w)*horner (q^(n+1)) k C := by
          rw [h]; ac_rfl
        _ = _ := by rw [←node_step hq n w]; ac_rfl

/-- A coboundary below the critical degree has zero sum coefficient by
coefficient, via the actual shifted endpoint rather than an assumed limit. -/
theorem coboundary_sum_zero {q w k : Nat} (hq : 1<q) (hk : (q-1)*k<w)
    (C : Nat → Series K) (j : Nat) :
    ∀ N, j+1<N →
      (degreeSum (fun n => endpoint q w k C (n+1)-endpoint q w k C n) N).coeff j=0 := by
  have telescopes (N : Nat) : degreeSum (fun n => endpoint q w k C (n+1)-endpoint q w k C n) N=
      endpoint q w k C N := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [degreeSum,ih,sub_eq_add_neg,add_comm (endpoint _ _ _ _ N),add_assoc,
        add_comm (-endpoint _ _ _ _ N),add_neg,add_zero]
  intro N hN
  rw [telescopes]
  cases N with
  | zero => omega
  | succ n =>
    have hb := degree_le_ellDegree (by omega : 0<q) n
    have hd := Nat.le_mul_of_pos_left (ellDegree q n) (show 0<w-(q-1)*k by omega)
    rw [endpoint,Xcoeff,if_neg (by omega)]


theorem pow_sum (F : Series K) (a b : Nat) :
    seriesPow F (a+b)=seriesPow F a*seriesPow F b := by
  induction a with
  | zero => simpa [seriesPow] using (one_mulS (seriesPow F b)).symm
  | succ a ih =>
    rw [Nat.succ_add,seriesPow,ih,←mul_assoc]
    rfl

theorem poly_bounded {q : Nat} (hq : 1<q) (n : Nat) :
    Bounded (poly (K:=K) q n) (ellDegree q n) := by
  induction n with
  | zero => exact bounded_X 0
  | succ n ih =>
    exact bounded_mul (node_bounded (by have := pow_grows hq (n+1); omega)) ih

theorem factor_clear (q n a : Nat) :
    seriesPow (poly (K:=K) q n) a*degreeFactor q n a=X (a*ellDegree q n) := by
  rw [degreeFactor_split]
  calc
    _ = X (a*ellDegree q n) * (seriesPow (poly q n) a * seriesPow (unit q n) a) := by ac_rfl
    _ = _ := by rw [←pow_product,poly_unit,pow_one,mul_one]

private abbrev cut (q D : Nat) (I : List Nat) : Series K := cutoff (degreeFactor q) D I

private theorem cut_poly_bounded {q : Nat} (hq : 1<q) (N : Nat) (I : List Nat) :
    Bounded (seriesPow (poly (K:=K) q N) I.sum*cut q (N+1) I) (I.sum*ellDegree q N) := by
  induction N generalizing I with
  | zero =>
    cases I with
    | nil =>
      change Bounded ((1:Series K)*1) 0
      rw [mul_one]; exact bounded_X 0
    | cons a E =>
      rw [show poly (K:=K) q 0=1 from rfl,pow_one,one_mulS]
      change Bounded (0+degreeFactor q 0 a*cut q 0 E) _
      rw [zero_add,degreeFactor_zero,one_mulS]
      cases E with
      | nil => simpa [ellDegree] using bounded_X (K:=K) 0
      | cons b E => exact bounded_zero _
  | succ N ih =>
    have previous (J : List Nat) : Bounded
        (seriesPow (poly (K:=K) q (N+1)) J.sum*cut q (N+1) J) (J.sum*ellDegree q (N+1)) := by
      rw [poly,pow_product,mul_assoc,ellDegree,Nat.mul_add]
      exact bounded_mul (bounded_pow (node_bounded (by have := pow_grows hq (N+1); omega)) _) (ih J)
    cases I with
    | nil =>
      change Bounded ((1:Series K)*1) (0*ellDegree q (N+1))
      rw [mul_one,Nat.zero_mul]; exact bounded_X 0
    | cons a E =>
      change Bounded (seriesPow _ _*(cut q (N+1) (a::E)+degreeFactor q (N+1) a*cut q (N+1) E)) _
      rw [mul_add]
      apply bounded_add (previous (a::E))
      rw [List.sum_cons,pow_sum]
      have ee (D P A B : Series K) : (D*P)*(A*B)=(D*A)*(P*B) := by ac_rfl
      rw [ee,factor_clear,Nat.add_mul]
      exact bounded_mul (bounded_X _) (previous E)

private theorem weighted_cut_bounded {q : Nat} (hq : 1<q) (N W : Nat) (I : List Nat) (h : I.sum≤W) :
    Bounded (seriesPow (poly (K:=K) q N) W*cut q (N+1) I) (W*ellDegree q N) := by
  have e := Nat.sub_add_cancel h
  conv => lhs; lhs; rhs; rw [←e]
  rw [pow_sum,mul_assoc]
  have H := bounded_mul (bounded_pow (poly_bounded (K:=K) hq N) (W-I.sum)) (cut_poly_bounded hq N I)
  rwa [←Nat.add_mul,e] at H

private theorem cut_stable {q : Nat} (hq : 0<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {a D j : Nat} (ha : 0<a) (E : List Nat) (h : j<ellDegree q D*a) :
    (cut (K:=K) q D (a::E)).coeff j=(li q (a::E)).coeff j := by
  have aux (T : Nat) (hT : D≤T) : (cut (K:=K) q T (a::E)).coeff j=(cut q D (a::E)).coeff j := by
    induction T with
    | zero => rw [show D=0 by omega]
    | succ T ih =>
      by_cases e : D=T+1
      · rw [e]
      · have ed : ellDegree q D≤ellDegree q T := by
          by_cases e : D=T
          · rw [e]; exact Nat.le_refl _
          · exact Nat.le_of_lt (ellDegree_lt hq (by omega))
        have hv := Nat.mul_le_mul_right a ed
        have hz : (degreeFactor (K:=K) q T a*cut q T E).coeff j=0 :=
          mul_coeff_zero_of_left (fun i hi => (degreeFactor_order hOne hd q T a).1 i (by omega))
        change (cut (K:=K) q T (a::E)).coeff j+(degreeFactor (K:=K) q T a*cut q T E).coeff j=_
        rw [hz,add_zero,ih (by omega)]
  let T := max D (j+1)
  exact (aux T (Nat.le_max_left ..)).symm.trans (li_coefficient_stable hq hOne hd E ha
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)))

private theorem ell_rec (q n : Nat) : ellDegree q (n+1)=q*ellDegree q n+q := by
  induction n with
  | zero => simp [ellDegree]
  | succ n ih =>
    conv => lhs; rw [ellDegree,ih]
    conv => rhs; rw [ellDegree,Nat.mul_add]
    rw [Nat.pow_succ q (n+1),Nat.mul_comm (q^(n+1)) q,Nat.add_assoc]

private theorem scalar_as_monomial (c : K) (F : Series K) : scale c F=monomial 0 c*F := by
  apply Series.ext; funext n
  simp [monomial_mul_coeff,scale]

private theorem cancel_poly (q N W : Nat) {L R : Series K}
    (h : seriesPow (poly q N) W*L = seriesPow (poly q N) W*R) : L=R := by
  have h' := congrArg (fun F : Series K => seriesPow (unit q N) W*F) h
  change seriesPow (unit q N) W*(seriesPow (poly q N) W*L)=seriesPow (unit q N) W*(seriesPow (poly q N) W*R) at h'
  simpa only [←mul_assoc,←pow_product,mul_comm (unit q N),poly_unit,pow_one,one_mulS] using h'

/-- If the weights are at most q times either first letter, proportional
completed values already have proportional finite sums at *every* cutoff. -/
theorem all_cutoffs_of_large_heads {q : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {a b W : Nat} (ha : 0<a) (hb : 0<b)
    (I J : List Nat) {c : K} (wa : (a::I).sum≤W) (wb : (b::J).sum≤W)
    (ba : W≤q*a) (bb : W≤q*b) (he : li q (a::I)=scale c (li q (b::J))) (D : Nat) :
    cut (K:=K) q D (a::I)=scale c (cut q D (b::J)) := by
  cases D with
  | zero =>
    rw [scalar_as_monomial]
    exact (mul_zero _).symm
  | succ N =>
    let T := seriesPow (poly (K:=K) q N) W
    have hbL := weighted_cut_bounded (K:=K) hq N W (a::I) wa
    have hbR := weighted_cut_bounded (K:=K) hq N W (b::J) wb
    have scalar_bounded : Bounded (monomial 0 c) 0 := by intro n hn; exact if_neg (by omega)
    rw [scalar_as_monomial]
    apply cancel_poly q N W
    apply Series.ext; funext j
    by_cases hj : j≤W*ellDegree q N
    · have sep (e : Nat) (ep : 0<e) (be : W≤q*e) : j<ellDegree q (N+1)*e := by
        have hv := Nat.mul_le_mul_right (ellDegree q N) be
        rw [ell_rec,Nat.add_mul]
        have hqv := Nat.mul_pos (by omega : 0<q) ep
        rw [show (q*ellDegree q N)*e=(q*e)*ellDegree q N by ac_rfl]
        omega
      have eqc (t : Nat) (ht : t≤j) :
          (cut (K:=K) q (N+1) (a::I)).coeff t=(monomial 0 c * cut q (N+1) (b::J)).coeff t := by
        have hl := cut_stable (by omega : 0<q) hOne hd ha I (Nat.lt_of_le_of_lt ht (sep a ha ba))
        have hr := cut_stable (by omega : 0<q) hOne hd hb J (Nat.lt_of_le_of_lt ht (sep b hb bb))
        rw [hl,he,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,hr]
        rfl
      change sumBelow (j+1) (fun i => T.coeff i.val * (cut q (N+1) (a::I)).coeff (j-i.val)) =
        sumBelow (j+1) (fun i => T.coeff i.val * (monomial 0 c*cut q (N+1) (b::J)).coeff (j-i.val))
      congr 1; funext i; rw [eqc _ (by omega)]
    · calc
        _ = 0 := hbL _ (by omega)
        _ = (monomial 0 c*(T*cut q (N+1) (b::J))).coeff j := by
          symm; exact bounded_mul scalar_bounded hbR j (by omega)
        _ = _ := by dsimp [T]; congr 1; ac_rfl

private theorem add_left_cancelS {u x y : Series K} (h : u+x=u+y) : x=y := by
  have e := congrArg (fun v : Series K => -u + v) h
  simpa only [←add_assoc,add_comm (-u) u,add_neg,zero_add] using e

private theorem factor_cancel {q D a : Nat} {F G : Series K}
    (h : degreeFactor q D a*F=degreeFactor q D a*G) : F=G := by
  have e := congrArg (fun S : Series K => seriesPow (poly q D) a*S) h
  change seriesPow (poly q D) a*(degreeFactor q D a*F)=seriesPow (poly q D) a*(degreeFactor q D a*G) at e
  rw [←mul_assoc,←mul_assoc,factor_clear] at e
  apply Series.ext; funext n
  have eh := congrArg (fun S : Series K => S.coeff (a*ellDegree q D+n)) e
  simpa [Xcoeff,Nat.add_sub_cancel_left] using eh

private theorem cutoff_order {q : Nat} (hq : 0<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (I : List Nat) (hp : ∀ a ∈ I, 0<a) (D : Nat) (hlen : I.length≤D) :
    HasXOrder (cut (K:=K) q D I) (minChainOrder (fun a d => ellDegree q d*a) I) :=
  (cutoff_sequence_profile_with (degreeFactor q) (fun a d => ellDegree q d*a) hOne hd I
    (fun a _ d => degreeFactor_order hOne hd q d a)
    (fun a ha _ _ h => Nat.mul_lt_mul_of_pos_right (ellDegree_lt hq h) (hp a ha))).after D hlen

private theorem peel {q a b : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {I J : List Nat} (pi : ∀ s ∈ I, 0<s) (pj : ∀ s ∈ J, 0<s) {c : K} (hc : c≠0)
    (h : ∀ D, cut (K:=K) q D (a::I)=monomial 0 c*cut q D (b::J)) :
    a=b ∧ ∀ D, cut (K:=K) q D I=monomial 0 c*cut q D J := by
  have inc (D : Nat) :
      degreeFactor (K:=K) q D a*cut q D I=monomial 0 c*(degreeFactor q D b*cut q D J) := by
    have e := h (D+1)
    change cut q D (a::I)+_ = monomial 0 c*(cut q D (b::J)+_) at e
    rw [mul_add,←h D] at e
    exact add_left_cancelS e
  let v (I : List Nat) := minChainOrder (fun s d => ellDegree q d*s) I
  let T := max I.length J.length
  have eq (D : Nat) (hT : T≤D) : ellDegree q D*a+v I=ellDegree q D*b+v J := by
    have m := inc D
    rw [←scalar_as_monomial] at m
    exact order_eq_of_scaled hd hc
      (hasXOrder_mul hd (degreeFactor_order hOne hd q D a)
        (cutoff_order (by omega) hOne hd I pi D (Nat.le_trans (Nat.le_max_left ..) hT)))
      (hasXOrder_mul hd (degreeFactor_order hOne hd q D b)
        (cutoff_order (by omega) hOne hd J pj D (Nat.le_trans (Nat.le_max_right ..) hT))) m
  have e1 := eq T (Nat.le_refl _)
  have e2 := eq (T+1) (by omega)
  rw [ellDegree,Nat.add_mul,Nat.add_mul] at e2
  have ab : a=b := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0<q) : 0<q^(T+1)) (by omega)
  subst b
  refine ⟨rfl,fun D => factor_cancel (q:=q) (D:=D) (a:=a) ?_⟩
  calc
    _ = monomial 0 c*(degreeFactor q D a*cut q D J) := inc D
    _ = _ := by ac_rfl

/-- All finite strict cutoffs determine the whole word and the scalar.
The proof successively peels the first letter by comparing at consecutive
outer degrees. No lower bounds on the sizes of individual letters enter. -/
theorem cutoff_sequence_injective {q : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (I J : List Nat) (pi : ∀ a ∈ I, 0<a) (pj : ∀ a ∈ J, 0<a)
    {c : K} (hc : c≠0) (h : ∀ D, cut (K:=K) q D I=scale c (cut q D J)) :
    I=J ∧ c=1 := by
  induction I generalizing J with
  | nil =>
    cases J with
    | nil =>
      have e := congrArg (fun S : Series K => S.coeff 0) (h 0)
      change 1=c*1 at e
      rw [mul_one] at e
      exact ⟨rfl,e.symm⟩
    | cons b J =>
      have e := congrArg (fun S : Series K => S.coeff 0) (h 0)
      change 1=c*0 at e
      rw [mul_zero] at e
      exact False.elim (hOne e)
  | cons a I ih =>
    cases J with
    | nil =>
      have e := congrArg (fun S : Series K => S.coeff 0) (h 0)
      change 0=c*1 at e
      rw [mul_one] at e
      exact False.elim (hc e.symm)
    | cons b J =>
      have pi' (s : Nat) (hs : s∈I) := pi s (List.mem_cons_of_mem a hs)
      have pj' (s : Nat) (hs : s∈J) := pj s (List.mem_cons_of_mem b hs)
      obtain ⟨ab,hh⟩ := peel hq hOne hd pi' pj' hc (fun D => (h D).trans (scalar_as_monomial ..))
      obtain ⟨ij,cc⟩ := ih J pi' pj' (fun D => (hh D).trans (scalar_as_monomial ..).symm)
      exact ⟨by rw [ab,ij],cc⟩

/-- Coaction-free separation in arbitrary depth whenever the larger weight
is at most q times the smaller first entry. -/
theorem large_head_separation {q : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {a b : Nat} (I J : List Nat) (pi : ∀ s ∈ a::I, 0<s) (pj : ∀ s ∈ b::J, 0<s)
    (hsize : max (a::I).sum (b::J).sum ≤ q*min a b) {c : K} (hc : c≠0)
    (rel : li q (a::I)=scale c (li q (b::J))) : a::I=b::J ∧ c=1 :=
  cutoff_sequence_injective hq hOne hd _ _ pi pj hc
    (all_cutoffs_of_large_heads hq hOne hd (pi a (List.mem_cons_self ..)) (pj b (List.mem_cons_self ..))
      I J (Nat.le_max_left ..) (Nat.le_max_right ..)
      (Nat.le_trans hsize (Nat.mul_le_mul_left _ (Nat.min_le_left ..)))
      (Nat.le_trans hsize (Nat.mul_le_mul_left _ (Nat.min_le_right ..))) rel)


/-- All strict chains below N use each individual degree at most once. -/
private def chainDen (q H : Nat) : Nat → Series K
  | 0 => 1
  | n+1 => seriesPow (poly q n) H * chainDen q H n

private def chainUnit (q H : Nat) : Nat → Series K
  | 0 => 1
  | n+1 => seriesPow (unit q n) H * chainUnit q H n

private def denomCost (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ellDegree q n + denomCost q n

private theorem chain_cancel (q H n : Nat) :
    chainUnit (K:=K) q H n*chainDen q H n=1 := by
  induction n with
  | zero => exact mul_one _
  | succ n ih =>
    rw [chainUnit,chainDen]
    calc
      _ = (seriesPow (poly q n) H*seriesPow (unit q n) H)*
        (chainUnit q H n*chainDen q H n) := by ac_rfl
      _ = _ := by rw [←pow_product,poly_unit,pow_one,ih,mul_one]

private theorem denomCost_gap {q : Nat} (hq : 1<q) (N : Nat) :
    (q-1)*denomCost q N + q*N = ellDegree q N := by
  induction N with
  | zero => simp [denomCost,ellDegree]
  | succ N ih =>
    rw [denomCost,Nat.mul_add,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm
      ((q-1)*denomCost q N) (q*N),←Nat.add_assoc ((q-1)*ellDegree q N)]
    have ee := Nat.add_mul (q-1) 1 (ellDegree q N)
    rw [show q-1+1=q by omega,Nat.one_mul] at ee
    rw [ell_rec]; omega

private theorem chain_bounded {q : Nat} (hq : 1<q) (H D : Nat) (I : List Nat)
    (cap : ∀ a ∈ I, a≤H) :
    Bounded (chainDen (K:=K) q H D*cut q D I) (H*denomCost q D) := by
  induction D generalizing I with
  | zero =>
    cases I with
    | nil =>
      change Bounded ((1:Series K)*1) (H*0)
      rw [mul_one,Nat.mul_zero]; exact bounded_X 0
    | cons a I =>
      change Bounded ((1:Series K)*0) _
      rw [mul_zero]; exact bounded_zero _
  | succ D ih =>
    have prev : Bounded (chainDen (K:=K) q H (D+1)*cut q D I) (H*denomCost q (D+1)) := by
      rw [chainDen,mul_assoc,denomCost,Nat.mul_add]
      exact bounded_mul (bounded_pow (poly_bounded hq D) H) (ih I cap)
    cases I with
    | nil => exact prev
    | cons a I =>
      change Bounded (chainDen (K:=K) q H (D+1)*(cut q D (a::I)+degreeFactor q D a*cut q D I)) _
      rw [mul_add]; apply bounded_add prev
      have ha := cap a (List.mem_cons_self ..)
      have ht := ih I (fun s hs => cap s (List.mem_cons_of_mem a hs))
      have hnorm : Bounded (seriesPow (poly (K:=K) q D) H*degreeFactor q D a) (H*ellDegree q D) := by
        conv => lhs; lhs; rhs; rw [←Nat.sub_add_cancel ha]
        rw [pow_sum,mul_assoc,factor_clear]
        have hb := bounded_mul (bounded_pow (poly_bounded (K:=K) hq D) (H-a)) (bounded_X (a*ellDegree q D))
        rwa [←Nat.add_mul,Nat.sub_add_cancel ha] at hb
      rw [chainDen,denomCost,Nat.mul_add]
      have e (A B C E : Series K) : (A*B)*(C*E)=(A*C)*(B*E) := by ac_rfl
      rw [e]
      exact bounded_mul hnorm ht

/-- A second, depth-independent range. Every index entry may be as large as
H, provided H≤(q−1)min(a,b) for the two first entries a and b. This criterion
uses the strictness of the degree chains to reduce the common denominator. -/
theorem bounded_letter_separation {q : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {a b H : Nat} (I J : List Nat) (pi : ∀ s ∈ a::I, 0<s) (pj : ∀ s ∈ b::J, 0<s)
    (bi : ∀ s ∈ a::I, s≤H) (bj : ∀ s ∈ b::J, s≤H)
    (hsize : H≤(q-1)*min a b) {c : K} (hc : c≠0)
    (rel : li q (a::I)=scale c (li q (b::J))) : a::I=b::J ∧ c=1 := by
  apply cutoff_sequence_injective hq hOne hd _ _ pi pj hc
  intro D
  rw [scalar_as_monomial]
  cases D with
  | zero => exact (mul_zero _).symm
  | succ D =>
    let P := chainDen (K:=K) q H (D+1)
    let P' := chainUnit (K:=K) q H (D+1)
    have he : P*cut q (D+1) (a::I)=P*(monomial 0 c*cut q (D+1) (b::J)) := by
      apply Series.ext; funext j
      by_cases h : j≤H*denomCost q (D+1)
      · have sep (e : Nat) (ep : 0<e) (be : min a b≤e) : j<ellDegree q (D+1)*e := by
          have hg := denomCost_gap hq (D+1)
          have hqN : 0<q*(D+1) := Nat.mul_pos (by omega) (by omega)
          have h' : (q-1)*denomCost q (D+1)<ellDegree q (D+1) := by omega
          have h1 := Nat.mul_le_mul_right (denomCost q (D+1)) (Nat.le_trans hsize (Nat.mul_le_mul_left (q-1) be))
          have h2 := Nat.mul_lt_mul_of_pos_right h' ep
          rw [show ((q-1)*e)*denomCost q (D+1)=((q-1)*denomCost q (D+1))*e by ac_rfl] at h1
          omega
        have eqc (t : Nat) (ht : t≤j) :
            (cut (K:=K) q (D+1) (a::I)).coeff t=(monomial 0 c*cut q (D+1) (b::J)).coeff t := by
          have ha := pi a (List.mem_cons_self ..)
          have hb := pj b (List.mem_cons_self ..)
          have hh := cut_stable (by omega : 0<q) hOne hd ha I
            (Nat.lt_of_le_of_lt ht (sep a ha (Nat.min_le_left ..)))
          have hk := cut_stable (by omega : 0<q) hOne hd hb J
            (Nat.lt_of_le_of_lt ht (sep b hb (Nat.min_le_right ..)))
          rw [hh,rel,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,hk]; rfl
        change sumBelow (j+1) (fun i => P.coeff i.val * (cut q (D+1) (a::I)).coeff (j-i.val)) =
          sumBelow (j+1) (fun i => P.coeff i.val*(monomial 0 c*cut q (D+1) (b::J)).coeff (j-i.val))
        congr 1; funext i; rw [eqc _ (by omega)]
      · have hl := chain_bounded (K:=K) hq H (D+1) _ bi
        have hr := chain_bounded (K:=K) hq H (D+1) _ bj
        have hs : Bounded (monomial 0 c) 0 := by intro n hn; exact if_neg (by omega)
        calc
          _ = 0 := hl _ (by omega)
          _ = (monomial 0 c*(P*cut q (D+1) (b::J))).coeff j :=
            (bounded_mul hs hr j (by omega)).symm
          _ = _ := by congr 1; ac_rfl
    have hh := congrArg (fun F : Series K => P'*F) he
    change P'*(P*cut q (D+1) (a::I))=P'*(P*(monomial 0 c*cut q (D+1) (b::J))) at hh
    simpa only [←mul_assoc,show P'*P=1 from chain_cancel q H (D+1),one_mulS] using hh

end MZV.Carlitz.Analytic

