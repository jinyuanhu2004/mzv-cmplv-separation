import ThakurOrdinaryNumerators
import EvenSingleton

/-! The limit of an arbitrary rational Carlitz cutoff numerator of divisible weight
is determined by its highest allowed coefficient. -/
namespace MZV.CarlitzCutoffLimits
open CutoffRing Thakur Carlitz Carlitz.Analytic CarlitzInterpolation CarlitzSubspace CarlitzInterpolationAmbient
  CarlitzCutoffInterpolation FieldMoments FiniteFieldAverage CarlitzCanonical OrdinaryGauge ValueAlgebra Joint WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local instance : CutoffRing R := ambientRing one dom
private local instance : Std.Associative (fun a b : R=>a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : R=>a*b) := ⟨mul_comm⟩

private theorem xi_vanishes {q : Nat} (hq : 1<q) :
    FractionLimit.Tends (fun n=>(incl one dom).cast (CarlitzSubspace.X (q^n))) (0:R) := by
  apply FractionLimit.lifted one
  intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
  have b : n<q^n := Nat.lt_pow_self (by omega : 1<q)
  exact if_neg (by omega)

private theorem invL_vanishes (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) :
    FractionLimit.Tends (fun n=>(invL (nodes one dom hq) n : R)) (0:R) := by
  let q:=A.elems.length
  let I:=incl one dom
  let N:=nodes one dom hq
  have l : FractionLimit.Tends (fun n=>I.cast (invEll q n)) (0:R) := by
    apply FractionLimit.lifted one
    intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
    exact (invEll_order one dom q n).1 i (by have:=degree_le_ellDegree (by dsimp[q];omega : 0<q) n;omega)
  apply FractionLimit.congr l 0
  intro n _
  have a : ell N n*I.cast (invEll q n)=1:=ell_inverse one dom A hp size hq n
  calc
    _ = (ell N n*invL N n)*I.cast (invEll q n) := by rw [unit_ell,one_mul]
    _ = (ell N n*I.cast (invEll q n))*invL N n := by ac_rfl
    _ = _ := by rw [a,one_mul]

theorem first_weight_identity (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (n : Nat) :
    let q:=A.elems.length;let N:=nodes one dom hq;let y:=iterate q θ n;let b:=bracket q θ 1
    powK y q*powK (invL N n) (q-1)=b*(incl one dom).cast (cutoff (powerSum A) n [q-1])+
      powK θ q*powK (invL N n) (q-1) := by
  let q:=A.elems.length
  let N:=nodes one dom hq
  let y:=iterate q θ n
  let I:=incl one dom
  let b:=bracket q θ 1
  let h:=powK (invL N n) (q-1)
  let yn:=powK y q
  let s:=powK θ q
  have norm : EvenSingleton.normalized N (q-1) n=I.cast (cutoff (powerSum A) n [q-1]) := by
    let k:=q-2
    have kq : k+1=q-1:=by dsimp[k,q];omega
    have ac:=actual_cutoff one dom A hp size hq n k (by rw [kq];exact Nat.dvd_refl _)
    rw [kq] at ac
    change cutoffCoeff N y (q-1)*h=_
    rw [ac]
    calc
      _ = (powK (ell N n) (q-1)*powK (invL N n) (q-1))*I.cast (cutoff (powerSum A) n [q-1]) := by dsimp [h,q,I,N];ac_rfl
      _ = _ := by rw [←pow_mul,unit_ell,pow_one_base,one_mul]
  have val:=EvenSingleton.first hq N n
  rw [norm,EvenSingleton.factor,Nat.pow_one] at val
  change I.cast (cutoff (powerSum A) n [q-1])= -(g N y 1*h) at val
  have ga : g N y 1=N.inv 0*(s-yn) := by
    change (N.inv 0*powK 1 q)*((s-yn)*powK 1 q)=_;rw [pow_one_base,mul_one,mul_one]
  have gap : -(s-yn)=yn-s := by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  have inv : b*N.inv 0=1:=N.unit 0
  have bval : b*I.cast (cutoff (powerSum A) n [q-1])=(yn-s)*h := by
    rw [val,ga,←neg_mul,←mul_neg,gap,←mul_assoc,←mul_assoc,inv,one_mul]
  change yn*h=b*I.cast _+s*h
  rw [bval,sub_mul,sub_plus]

theorem top_limit (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) :
    let q:=A.elems.length;let N:=nodes one dom hq;let b:=bracket q θ 1;
    FractionLimit.Tends (fun n=>powK (iterate q θ n) q*powK (invL N n) (q-1))
      (b*(incl one dom).cast (zeta A [q-1])) := by
  let q:=A.elems.length
  let N:=nodes one dom hq
  let b:=bracket q θ 1
  have van:=FractionLimit.power one dom (invL_vanishes one dom A hp size hq) (q-1)
  rw [pow_zero_base (by dsimp [q];omega : 0<q-1)] at van
  have corr:=FractionLimit.product (FractionLimit.const (powK (K:=R) θ q)) van
  change FractionLimit.Tends _ (powK θ q*0:R) at corr;rw [mul_zero] at corr
  have singleton:=FractionLimit.singleton one dom A (a:=q-1) (by dsimp[q];omega)
  have lim:=FractionLimit.sum (FractionLimit.product (FractionLimit.const b) singleton) corr
  change FractionLimit.Tends _ ((b*(incl one dom).cast (zeta A [q-1]))+0:R) at lim
  rw [add_zero] at lim
  exact FractionLimit.congr lim 0 (fun n _=>(first_weight_identity one dom A hp size hq n).symm)


theorem normalized_limit (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k : Nat) (P : Polynomial.Poly R) (bd : Bounded P.val (A.elems.length*k)) :
    let q:=A.elems.length;let N:=nodes one dom hq;let b:=bracket q θ 1;
    FractionLimit.Tends (fun n=>powK (invL N n) ((q-1)*k)*(Polynomial.evaluate (iterate q θ n)).cast P)
      (P.val.coeff (q*k)*powK (b*(incl one dom).cast (zeta A [q-1])) k) := by
  let q:=A.elems.length
  let N:=nodes one dom hq
  let I:=incl one dom
  let y:=iterate q θ
  let ξ:=fun n=>I.cast (CarlitzSubspace.X (q^n))
  let U:=fun n=>powK (y n) q*powK (invL N n) (q-1)
  let u:=bracket q θ 1*I.cast (zeta A [q-1])
  let w:=(q-1)*k
  let m:=q*k
  have hu : FractionLimit.Tends U u := top_limit one dom A hp size hq
  have hx : FractionLimit.Tends ξ (0:R):=xi_vanishes one dom hq
  have inv (n : Nat) : y n*ξ n=1 := by rw [show y n=powK θ (q^n) from iterate_power ..];exact theta_exponents one dom _
  have mon (i n : Nat) (le : i≤m) : powK (invL N n) w*powK (y n) i=powK (U n) k*powK (ξ n) (m-i) := by
    have h : powK (y n) m=powK (y n) i*powK (y n) (m-i) := by
      rw [←FieldMoments.pow_add];congr 1;omega
    have unit : powK (y n) (m-i)*powK (ξ n) (m-i)=1 := by rw [←pow_mul,inv,pow_one_base]
    dsimp only [U];rw [pow_mul,pow_iters,pow_iters]
    change _=(powK (y n) m*powK (invL N n) w)*_
    rw [h]
    calc
      _ = (powK (invL N n) w*powK (y n) i)*1 := (mul_one _).symm
      _ = _ := by rw [←unit];ac_rfl
  let a:=fun i n=>powK (invL N n) w*(P.val.coeff i*powK (y n) i)
  let A₀:=fun i=>if i=m then P.val.coeff i*powK u k else (0:R)
  have each (i : Nat) (hi : i<m+1) : FractionLimit.Tends (a i) (A₀ i) := by
    have h:=FractionLimit.product (FractionLimit.const (P.val.coeff i)) (FractionLimit.product
      (FractionLimit.power one dom hu k) (FractionLimit.power one dom hx (m-i)))
    have equ : P.val.coeff i*(powK u k*powK (0:R) (m-i))=A₀ i := by
      by_cases e : i=m
      · rw [e,Nat.sub_self,powK,mul_one];exact (if_pos rfl).symm
      · rw [pow_zero_base (by omega : 0<m-i),mul_zero,mul_zero];exact (if_neg e).symm
    change FractionLimit.Tends _ (P.val.coeff i*(powK u k*powK (0:R) (m-i))) at h
    rw [equ] at h
    apply FractionLimit.congr h 0;intro n _
    change P.val.coeff i*(powK (U n) k*powK (ξ n) (m-i))=_
    rw [←mon i n (by omega)];dsimp [a];ac_rfl
  have lim:=FractionLimit.finiteSum one dom a A₀ (m+1) each
  have zeroes (d : Nat) (le : d≤m) : degreeSum A₀ d=0 := by
    induction d with
    | zero => rfl
    | succ d ih=>rw [degreeSum,ih (by omega),show A₀ d=0 from if_neg (by omega),add_zero]
  rw [degreeSum,zeroes m (Nat.le_refl _),zero_add,show A₀ m=P.val.coeff m*powK u k from if_pos rfl] at lim
  apply FractionLimit.congr lim 0;intro n _
  change degreeSum (fun i=>powK (invL N n) w*(P.val.coeff i*powK (y n) i)) (m+1)=
    powK (invL N n) w*(Polynomial.evaluate (y n)).cast P
  rw [degree_scale];exact congrArg (powK (invL N n) w*·) (Polynomial.value_eq _ P bd).symm

theorem euler_of_numerator (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {w : Nat} (dv : A.elems.length-1∣w) (S : Nat→Series K) (v : Series K)
    (lim : Weak.Limit S v) (num : OrdinaryGauge.Numerator one dom hq w S) :
    Geometric.RationalMultiple v (seriesPow (li A.elems.length [A.elems.length-1]) (w/(A.elems.length-1))) := by
  let q:=A.elems.length
  let k:=w/(q-1)
  let N:=nodes one dom hq
  let I:=incl one dom
  let b:=bracket q θ 1
  have pd : 0<q-1 := by dsimp[q];omega
  have ew : (q-1)*k=w := Nat.mul_div_cancel' dv
  obtain ⟨P,bd,rat,ev⟩:=num
  have m : q*w/(q-1)=q*k := by rw [←ew,show q*((q-1)*k)=(q-1)*(q*k) by ac_rfl,Nat.mul_div_cancel_left _ pd]
  change Bounded P.val (q*w/(q-1)) at bd;rw [m] at bd
  have ll:=normalized_limit one dom A hp size hq k P bd
  have le : FractionLimit.Tends (fun n=>I.cast (S n)) (P.val.coeff (q*k)*powK (b*I.cast (zeta A [q-1])) k) := by
    apply FractionLimit.congr ll 0;intro n _
    change powK (invL N n) ((q-1)*k)*(Polynomial.evaluate _).cast P=_
    rw [ew,ev n,←mul_assoc,←pow_mul,mul_comm (invL N n) _,unit_ell,pow_one_base,one_mul]
  have exact:=FractionLimit.unique (FractionLimit.lifted one lim) le
  have e : zeta A [q-1]=li q [q-1] := by
    apply zeta_eq_li_of_degreeFactors;intro a ha d;obtain rfl:=List.mem_singleton.mp ha
    exact CarlitzSubspace.actual_small_power A one dom hp size hq d _ pd (by omega)
  have coeff : (seriesPow (li (K:=K) q [q-1]) k).coeff 0=1 := by
    rw [←e];induction k with
    | zero=>rfl
    | succ j ih=>rw [seriesPow,mul_constant,singleton_constant,ih,mul_one]
  let r:=P.val.coeff (q*k)*powK b k
  have rb : IsRational dom b := by
    change IsRational dom (powK θ q-θ:R)
    exact (rational_closed one dom).sub (rational_power one dom (theta_rational one dom) q) (theta_rational one dom)
  apply rational_multiple_from_ambient A one dom hq _ _ (fun h=>one (coeff.symm.trans h)) r
    (rational_mul dom (rat _) (rational_power one dom rb k))
  change I.cast v=r*I.cast (seriesPow (li q [q-1]) k)
  rw [series_pow,I.pow,←e]
  change I.cast v=P.val.coeff (q*k)*powK (b*I.cast (zeta A [q-1])) k at exact
  rw [exact,pow_mul];dsimp only [r];ac_rfl

end MZV.CarlitzCutoffLimits
