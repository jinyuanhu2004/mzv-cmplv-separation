import CarlitzOneLetter
import SameIndex

namespace MZV.CarlitzSubspace

open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage
variable {K : Type u} {R : Type v} {T : Type w} [CutoffRing K] [CutoffRing R] [CutoffRing T]

def comp (E : ScalarMap R T) (C : ScalarMap K R) : ScalarMap K T where
  cast a := E.cast (C.cast a)
  zero := by rw [C.zero,E.zero]
  one := by rw [C.one,E.one]
  add a b := by rw [C.add,E.add]
  mul a b := by rw [C.mul,E.mul]

theorem map_sub (E : ScalarMap R T) (a b : R) : E.cast (a-b)=E.cast a-E.cast b := by
  simp only [sub_eq_add_neg,E.add,E.neg]

theorem map_iter (E : ScalarMap R T) (q d : Nat) (a : R) :
    E.cast (iterate q a d)=iterate q (E.cast a) d := by rw [iterate_power,E.pow,iterate_power]

theorem map_P (E : ScalarMap R T) (q d : Nat) (t b c : R) :
    E.cast (P q t d b c)=P q (E.cast t) d (E.cast b) (E.cast c) := by
  induction d generalizing b c with
  | zero => rfl
  | succ d ih => simp only [P,map_sub,E.mul,E.pow,map_iter,ih,E.one]

theorem map_D (E : ScalarMap R T) (q d : Nat) (t : R) :
    E.cast (D q t d)=D q (E.cast t) d := by simp only [D,map_P,E.pow,E.one]

theorem map_deriv (E : ScalarMap R T) (q d : Nat) (t c : R) :
    E.cast (deriv q t c d)=deriv q (E.cast t) (E.cast c) d := by
  induction d with
  | zero => exact E.one
  | succ d ih => simp only [deriv,E.mul,E.neg,E.pow,map_D,map_iter,ih]

theorem map_coeffPoly (E : ScalarMap R T) (C : ScalarMap K R) (t : R) (l : List K) :
    E.cast (coeffPoly C t l)=coeffPoly (comp E C) (E.cast t) l := by
  induction l with
  | nil => exact E.zero
  | cons a l ih => simp only [coeffPoly,E.add,E.mul,ih,comp]

private abbrev Lift {R : Type v} [CutoffRing R] (r : R) : Series R := constants.cast r

theorem pow_zero_polynomial {q : Nat} (hq : 1<q) (t : R) (d : Nat) (c : R) : P q t d 0 c=0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change powK (P q t d 0 c) q-_*P q t d 0 c=0
    rw [ih,pow_zero_base (by omega),mul_zero,sub_eq_add_neg,add_neg]

theorem P_sub {q : Nat} (F : Frobenius R q) (t : R) (d : Nat) (b c v : R) :
    P q t d (b-v) c = P q t d b c - P q t d v c := by
  have neg : P q t d (-v) c= -P q t d v c := by
    apply neg_unique
    rw [←P_add F,left_neg,pow_zero_polynomial F.size]
  rw [sub_eq_add_neg,P_add F,neg,sub_eq_add_neg]

/-- Exact generating function for the reciprocal powers of a unit after
subtracting the auxiliary variable. -/
def reciprocalMoments (v : R) : Series R := ⟨fun n => powK v (n+1)⟩

theorem affine_reciprocal (a v : R) (h : a*v=1) :
    (Lift a-X 1)*reciprocalMoments v=1 := by
  rw [sub_mul]
  apply Series.ext
  funext n
  change ((Lift a)*reciprocalMoments v).coeff n - (X 1*reciprocalMoments v).coeff n=_
  change (monomial 0 a*reciprocalMoments v).coeff n - (X 1*reciprocalMoments v).coeff n=_
  rw [monomial_mul_coeff,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
  cases n with
  | zero =>
    rw [if_neg (by decide : ¬1≤0)]
    change a*(v*1)-0=1
    rw [mul_one,h,sub_eq_add_neg,neg_zero,add_zero]
  | succ n =>
    rw [if_pos (by omega),Nat.add_sub_cancel,one_mul]
    change a*(v*powK v (n+1))-powK v (n+1)=0
    rw [←mul_assoc,h,one_mul,sub_eq_add_neg,add_neg]

/-- The complete local moment series for the normalized monic denominators.
The formal variable Y shifts the unit denominators from u to u−Y. -/
def moments (A : Alphabet K) (d : Nat) : Series (Series K) :=
  trace (monics A d) (fun l => reciprocalMoments (inv l))

theorem generating_identity (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (d : Nat) :
    P A.elems.length (Lift (X (K:=K) 1)) d (1-X 1) (Lift (X 1))*moments A d =
      Lift (deriv A.elems.length (X 1) (X 1) d) := by
  let S := Series K
  let Z := Series S
  have ch := characteristic_of_prime_power A hOne hd hp size
  have second : Frobenius Z A.elems.length := by
    refine ⟨hq,?_⟩
    intro a b
    rw [size]
    exact FieldFrobenius.pow_add_prime_power hp.1
      (FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic ch))
      (FieldFrobenius.series_domain (FieldFrobenius.series_domain hd)) f a b
  dsimp only [Lift]
  rw [map_deriv]
  apply partial_fractions A hOne hd second (comp constants constants)
  intro l _
  have he : (1-X 1) + Lift (X (K:=K) 1)*
      coeffPoly (comp constants constants) (Lift (X 1)) l = Lift (denominator l)-X 1 := by
    dsimp only [Lift]
    rw [←map_coeffPoly,←constants.mul,←den_at,constants.add,constants.one]
    simp only [sub_eq_add_neg]
    rw [add_assoc,add_comm (-X 1),←add_assoc]
  rw [he]
  exact affine_reciprocal _ _ (denominator_mul_inverse l)

/-- At an unshifted origin, the linearized subspace polynomial has linear
coefficient equal to the formal derivative. All terms between degrees 1 and q
vanish, including over coefficient rings of mixed auxiliary variables. -/
theorem first_jet {q : Nat} (F : Frobenius (Series R) q) (t c : R) (d : Nat) :
    ∃ W : Series R, P q (Lift t) d (X 1) (Lift c) =
      X 1*Lift (deriv q t c d)+X q*W := by
  have hq := F.size
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  induction d with
  | zero =>
    refine ⟨0,?_⟩
    change X 1=X 1*constants.cast (1:R)+X q*0
    rw [constants.one,mul_one,mul_zero,add_zero]
  | succ d ih =>
    obtain ⟨W,hw⟩ := ih
    let C := powK (iterate q c d*D q t d) (q-1)
    let D0 := deriv q t c d
    let U := Lift D0 + X (q-1)*W
    have e : P q (Lift t) d (X 1) (Lift c)=X 1*U := by
      rw [hw]
      dsimp only [U,D0]
      rw [mul_add,←mul_assoc,Xadd,show 1+(q-1)=q by omega]
    refine ⟨powK U q-Lift C*W,?_⟩
    have coeff : powK (iterate q (Lift c) d*D q (Lift t) d) (q-1)=Lift C := by
      dsimp only [C,Lift]
      rw [constants.pow,constants.mul,map_iter,map_D]
    change powK (P q (Lift t) d (X 1) (Lift c)) q-
      powK (iterate q (Lift c) d*D q (Lift t) d) (q-1)*P q (Lift t) d (X 1) (Lift c)=_
    rw [coeff,show powK (P q (Lift t) d (X 1) (Lift c)) q=X q*powK U q from
      (congrArg (powK · q) e).trans (by rw [pow_mul,Xpow,Nat.one_mul]),hw,mul_add]
    change _=X 1*Lift ((-C)*D0)+X q*(powK U q-Lift C*W)
    dsimp only [Lift]
    rw [constants.mul,constants.neg,neg_mul,mul_neg,mul_sub]
    have h1 : constants.cast C*(X 1*constants.cast D0)=X 1*(constants.cast C*constants.cast D0) := by ac_rfl
    have h2 : constants.cast C*(X q*W)=X q*(constants.cast C*W) := by ac_rfl
    rw [h1,h2]
    let x := X q*powK U q
    let b := X 1*(constants.cast C*constants.cast D0)
    let c' := X q*(constants.cast C*W)
    change x-(b+c')= -b+(x-c')
    rw [sub_eq_add_neg,sub_eq_add_neg]
    have hneg : -(b+c')= -b + -c' := by
      symm
      apply neg_unique
      letI : Std.Associative (fun x y : Series R => x+y) := ⟨add_assoc⟩
      letI : Std.Commutative (fun x y : Series R => x+y) := ⟨add_comm⟩
      calc
        _ = (-b+b)+(-c'+c') := by ac_rfl
        _ = _ := by rw [left_neg,left_neg,add_zero]
    rw [hneg,←add_assoc,add_comm x,add_assoc]

private theorem trace_coeff {α : Type s} (ls : List α) (g : α → Series R) (n : Nat) :
    (trace ls g).coeff n=trace ls (fun a => (g a).coeff n) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => exact congrArg (fun z : R => (g a).coeff n+z) ih

private theorem moments_recurrence {q : Nat} (N D U : R) (M W : Series R)
    (h : (Lift N-(X 1*Lift D+X q*W))*M=Lift D)
    (hc : N*U=D) (unit : ∃ v, N*v=1) (n : Nat) (hn : n<q) :
    M.coeff n=powK U (n+1) := by
  have cancel {a b : R} (eq : N*a=N*b) : a=b := by
    obtain ⟨v,hv⟩ := unit
    have z := congrArg (fun t => v*t) eq
    change v*(N*a)=v*(N*b) at z
    rw [←mul_assoc v N,←mul_assoc v N,mul_comm v N,hv,one_mul,one_mul] at z
    exact z
  rw [sub_mul,add_mul,mul_assoc (X 1),mul_assoc (X q)] at h
  have coeff (i : Nat) (hi : i<q) :
      N*M.coeff i-(if 1≤i then D*M.coeff (i-1) else 0)=(if i=0 then D else 0) := by
    have he := congrArg (fun z : Series R => z.coeff i) h
    change ((monomial 0 N)*M).coeff i-
      ((X 1*(monomial 0 D*M)).coeff i+(X q*(W*M)).coeff i)=(if i=0 then D else 0) at he
    simpa only [X,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,if_neg (by omega : ¬q≤i),
      one_mul,add_zero] using he
  induction n with
  | zero =>
    have hh := coeff 0 hn
    rw [if_neg (by decide),if_pos rfl,sub_eq_add_neg,neg_zero,add_zero,←hc] at hh
    exact (cancel hh).trans (mul_one U).symm
  | succ n ih =>
    have hh := coeff (n+1) hn
    rw [if_pos (by omega),Nat.add_sub_cancel,if_neg (by omega),
      ih (by omega),←hc,mul_assoc] at hh
    apply cancel
    simpa only [sub_plus,hh,zero_add] using
      (sub_plus (N*M.coeff (n+1)) (N*(U*powK U (n+1)))).symm

/-- Up to s=q the characteristic-q gap in the linearized polynomial forces
the s-th power sum to be the s-th power of the first power sum. -/
theorem small_power_moment (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (d b : Nat) (hb : 0<b)
    (bound : b≤A.elems.length) :
    trace (monics A d) (fun l => powK (inv l) b)=powK (U A d) b := by
  let q := A.elems.length
  have F := series_frobenius A hOne hd hp size hq
  have ch := characteristic_of_prime_power A hOne hd hp size
  have second : Frobenius (Series (Series K)) q := by
    refine ⟨hq,?_⟩
    intro x y
    dsimp only [q]
    rw [size]
    exact FieldFrobenius.pow_add_prime_power hp.1
      (FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic ch))
      (FieldFrobenius.series_domain (FieldFrobenius.series_domain hd)) f x y
  obtain ⟨W,hW⟩ := first_jet second (X (K:=K) 1) (X 1) d
  have H := generating_identity A hOne hd hp size hq d
  change P q _ d (1-X 1) _*moments A d=Lift (deriv q (X 1) (X 1) d) at H
  rw [P_sub second, hW] at H
  have N : P q (Lift (X (K:=K) 1)) d 1 (Lift (X 1))=Lift (den q d) := by
    change _=constants.cast (P q (X 1) d 1 (X 1))
    rw [map_P,constants.one]
  rw [N] at H
  have hn : b-1<q := by dsimp only [q]; omega
  have eq := moments_recurrence _ _ _ _ _ H (cleared A hOne hd F d) (unit_den F d) (b-1) hn
  change (trace (monics A d) (fun l => reciprocalMoments (inv l))).coeff (b-1)=_ at eq
  rw [trace_coeff] at eq
  change trace _ (fun l => powK (inv l) (b-1+1))=powK _ (b-1+1) at eq
  simpa only [show b-1+1=b by omega] using eq

theorem actual_small_power (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (d b : Nat) (hb : 0<b)
    (bound : b≤A.elems.length) : powerSum A d b=degreeFactor (K:=K) A.elems.length d b := by
  have low := small_power_moment A hOne hd hp size hq d b hb bound
  have interp := powerSum_one A hOne hd hp size hq d
  rw [sum_one,degreeFactor,seriesPow,seriesPow,mul_one] at interp
  unfold powerSum
  rw [as_sum]
  calc
    _ = trace (monics A d) (fun l => X (d*b)*powK (inv l) b) := by
      apply trace_congr
      intro l hl
      rw [reciprocal_singleton_power]
      have term : reciprocalPower l 1=X d*inv l := by
        apply Series.ext;funext n
        rw [monomial_mul_coeff,one_mul]
        change (if l.length*1≤n then (seriesPow (inv l) 1).coeff _ else 0)=_
        rw [(mem_monics ..).1 hl,Nat.mul_one,seriesPow,seriesPow,mul_one]
      rw [term,pow_mul,Xpow]
    _ = _ := by rw [trace_mul,low,←Xpow,←pow_mul,interp,degreeFactor,series_pow]

/-- The full pure-letter identity, including weights whose p-free part lies
strictly between 1 and the field cardinality. -/
theorem pure_degree_factor (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {s : Nat}
    (pure : Carlitz.PureWeight p A.elems.length s) (d : Nat) :
    powerSum A d s=degreeFactor (K:=K) A.elems.length d s := by
  obtain ⟨j,b,hb,bd,_,rfl⟩ := pure
  rw [Nat.mul_comm (p^j) b,powerSum_scale_prime_power A hOne hd hp size,
    actual_small_power A hOne hd hp size hq d b hb bd]
  simp only [degreeFactor,series_pow,pow_iters]

theorem pure_word_values (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (w : List Nat)
    (pure : ∀ a∈w, Carlitz.PureWeight p A.elems.length a) : zeta A w=li A.elems.length w := by
  apply zeta_eq_li_of_degreeFactors
  exact fun a ha => pure_degree_factor A hOne hd hp size hq (pure a ha)

end MZV.CarlitzSubspace

