import CarlitzCanonicalOrders

/-! The actual translated Taylor polynomial of a canonical strict Thakur cutoff. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace
  CarlitzInterpolation CarlitzInterpolationAmbient CarlitzPellarin ValueAlgebra Joint

variable {R : Type u} [CutoffRing R]

theorem map_window {S : Type v} [CutoffRing S] (I : ScalarMap R S) (q B : Nat) (T y : R) (r : Nat) :
    I.cast (window q B T y r)=window q B (I.cast T) (I.cast y) r := by
  induction r generalizing B with
  | zero => exact I.one
  | succ r ih => rw [window,I.mul,map_sub,I.pow,ih];rfl

theorem map_product {S : Type v} [CutoffRing S] (I : ScalarMap R S) (q : Nat) (t y : R) (k : Nat) :
    I.cast (product q t y k)=product q (I.cast t) (I.cast y) k := by
  induction k with
  | zero => exact I.one
  | succ k ih => rw [product,I.mul,map_sub,map_iter,ih];rfl

theorem map_special {S : Type v} [CutoffRing S] (I : ScalarMap R S) {q : Nat} (N : Nodes R q) (k : Nat) (y : R) :
    I.cast (specialPolynomial N k y)=specialPolynomial (mapNodes I N) k (I.cast y) := by
  rw [specialPolynomial,I.mul,map_product,I.pow,map_invL];rfl

private theorem flip_sub (a b : R) : a-b= -(b-a) := by
  apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem minus_window (q B : Nat) (T t : R) (r : Nat) :
    window q B T t r=powK (-1:R) r*fixedProduct q B T t r := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction r generalizing B with
  | zero => exact (mul_one _).symm
  | succ r ih =>
    rw [window,fixedProduct,ih,flip_sub T,powK]
    rw [show -(powK t B-T)=(-1)*(powK t B-T) by rw [neg_mul,one_mul]];ac_rfl

theorem window_last (q B : Nat) (T y : R) (r : Nat) :
    window q B T y (r+1)=window q B T y r*(T-powK y (B*q^r)) := by
  induction r generalizing B with
  | zero => simp [window,mul_one,one_mul]
  | succ r ih =>
    change (T-powK y B)*window q (q*B) T y (r+1)=((T-powK y B)*window q (q*B) T y r)*_
    rw [ih,mul_assoc,Nat.pow_succ,show q*B*q^r=B*(q^r*q) by ac_rfl]

/-- Translate the same polynomial as in canonical_polynomial_cutoff by y=θ+Z. -/
def translated {q : Nat} (N : Nodes R q) (B g k r : Nat) (c : R) : Series R :=
  let y := constants.cast N.t+X 1
  constants.cast c*(window q B (constants.cast (powK N.t (B*q^r))) y (r+1)*
    powK (specialPolynomial (mapNodes constants N) k y) g)

private theorem at_center {q : Nat} (N : Nodes R q) (k : Nat) : specialPolynomial N k N.t=1 := by
  exact (specialPolynomial_node N k 0).trans (by change 1*1=1;rw [mul_one])

private theorem zero_y (t : R) : constantTerm.cast (constants.cast t+X 1)=t := by
  change t+0=t;exact add_zero _

private theorem center_map {q : Nat} (N : Nodes R q) : mapNodes constantTerm (mapNodes constants N)=N := by
  cases N;rfl

private theorem translated_factor {p q : Nat} (F : Frobenius (Series R) p)
    (N : Nodes R q) (B g k r : Nat) (vpow : ∃ j,B*q^r=p^j) (c : R) :
    let V := B*q^r; let T := powK N.t V; let y := constants.cast N.t+X 1;
    translated N B g k r c=X V * (-(constants.cast c)*(window q B (constants.cast T) y r*
      powK (specialPolynomial (mapNodes constants N) k y) g)) := by
  let V := B*q^r
  let T := powK N.t V
  let y := constants.cast N.t+X 1
  have exp : powK y V=constants.cast T+X V := by
    obtain ⟨j,e⟩ := vpow
    have pr : iterate p y j=iterate p (constants.cast N.t) j+iterate p (X 1) j := by
      clear e
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate,ih,F.add];rfl
    simp only [iterate_power,←constants.pow,Xpow,Nat.one_mul] at pr
    change powK y (B*q^r)=constants.cast (powK N.t (B*q^r))+X (B*q^r)
    rw [e];exact pr
  have dif : constants.cast T-powK y V= -X V := by
    rw [exp]
    apply neg_unique;rw [sub_eq_add_neg]
    letI : Std.Associative (fun x y : Series R => x+y) := ⟨add_assoc⟩
    letI : Std.Commutative (fun x y : Series R => x+y) := ⟨add_comm⟩
    calc
      _ = (constants.cast T+X V)+(-(constants.cast T+X V)) := by ac_rfl
      _ = 0 := add_neg _
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  change constants.cast c*(window q B (constants.cast T) y (r+1)*_)=_
  rw [window_last,dif,show -X (K:=R) V=X V*(-1) by rw [mul_neg,mul_one],
    show -constants.cast c=constants.cast c*(-1) by rw [mul_neg,mul_one]]
  ac_rfl

/-- The first nonzero coefficient of the translated canonical cutoff, with
the sign valid in every depth and characteristic. -/
theorem root_coefficient {p q : Nat} (F : Frobenius (Series R) p) (one : (1:R)≠0)
    (N : Nodes R q) (B g k r : Nat) (vpow : ∃ j,B*q^r=p^j) (c : R)
    (den : (powK N.t g-powK N.t (B*q^r))*fixedProduct q B (powK N.t (B*q^r)) N.t r*c=1) :
    HasXOrder (translated N B g k r c) (B*q^r) ∧
    (powK N.t g-powK N.t (B*q^r))*(translated N B g k r c).coeff (B*q^r)=powK (-1:R) (r+1) := by
  let V := B*q^r
  let T := powK N.t V
  let z := powK N.t g-T
  let y := constants.cast N.t+X 1
  let J := -constants.cast c*(window q B (constants.cast T) y r*
    powK (specialPolynomial (mapNodes constants N) k y) g)
  have eq : translated N B g k r c=X V*J := translated_factor F N B g k r vpow c
  have val : J.coeff 0=(-c)*(powK (-1:R) r*fixedProduct q B T N.t r) := by
    change constantTerm.cast (-(constants.cast c)*(window q B (constants.cast T) y r*
      powK (specialPolynomial (mapNodes constants N) k y) g))=_
    rw [constantTerm.mul,constantTerm.neg,constantTerm.mul,map_window,constantTerm.pow,map_special,
      show constantTerm.cast (constants.cast c)=c from rfl,show constantTerm.cast (constants.cast T)=T from rfl,
      show constantTerm.cast y=N.t from zero_y N.t,center_map,at_center,pow_one_base,mul_one,minus_window]
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  have atV : (translated N B g k r c).coeff V=J.coeff 0 := by
    rw [eq,monomial_mul_coeff,if_pos (Nat.le_refl _),Nat.sub_self,one_mul]
  have lead : z*(translated N B g k r c).coeff V=powK (-1:R) (r+1) := by
    rw [atV,val,show -c=(-1)*c by rw [neg_mul,one_mul]]
    calc
      _ = (z*fixedProduct q B T N.t r*c)*((-1)*powK (-1:R) r) := by ac_rfl
      _ = _ := by rw [den,one_mul];rfl
  refine ⟨⟨fun i hi => ?_,fun e => ?_⟩,lead⟩
  · rw [eq,monomial_mul_coeff,if_neg (by omega)]
  · change (translated N B g k r c).coeff V=0 at e
    rw [e,mul_zero] at lead
    have unit : powK (-1:R) (r+1)*powK (-1:R) (r+1)=1 := by
      rw [←pow_mul,neg_mul,mul_neg,mul_one,negneg,pow_one_base]
    rw [←lead,zero_mul] at unit
    exact one unit.symm

variable {K : Type v} [CutoffRing K]
variable (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- Exact jet at y=θ of the interpolating polynomial for the genuine strict
Thakur cutoff. The same c is used in every finite cutoff identity. -/
theorem actual_canonical_root (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {g B : Nat} (hg : ∃ j,g=p^j) (k : Nat) (ratio : B=A.elems.length^(k+1)*g)
    (r : Nat) :
    let q := A.elems.length; let t := theta one dom; let V := B*q^r; let T := powK t V; let N := nodes one dom hq;
    ∃ c, (∀ n,powK (ell N n) (V-g)*(incl one dom).cast (cutoff (powerSum A) n (word q B g r))=
      c*(window q B T (iterate q t n) (r+1)*powK (specialPolynomial N k (iterate q t n)) g)) ∧
      HasXOrder (translated N B g k r c) V ∧
      (powK t g-T)*(translated N B g k r c).coeff V=powK (-1:Coefficient one dom) (r+1) := by
  obtain ⟨c,den,ev⟩ := canonical_polynomial_cutoff one dom A hp size hq hg k ratio r
  have vpow : ∃ j,B*A.elems.length^r=p^j := by
    obtain ⟨j,hj⟩ := hg
    refine ⟨(f*(k+1)+j)+f*r,?_⟩
    rw [ratio,hj,size,Nat.pow_add p (f*(k+1)+j) (f*r),Nat.pow_add p (f*(k+1)) j,Nat.pow_mul,Nat.pow_mul]
  have ch := scalar_characteristic one dom (characteristic_of_prime_power A one dom hp size)
  have F : Frobenius (Series (Coefficient one dom)) p := ⟨hp.1,FieldFrobenius.pow_add_prime hp.1
    (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain (ambient_domain one dom))⟩
  have scalarOne : (1:Coefficient one dom)≠0 := by
    intro eq;apply one
    have zero : (incl one dom).cast (1:Series K)=(incl one dom).cast 0 := by rw [(incl one dom).one,(incl one dom).zero,eq]
    exact congrArg (fun f : Series K => f.coeff 0) (embed_injective one dom zero)
  exact ⟨c,ev,root_coefficient F scalarOne (nodes one dom hq) B g k r vpow c den⟩

end MZV.CarlitzCanonical
