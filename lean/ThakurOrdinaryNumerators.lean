import InterpolationRational

/-! Construct ordinary bounded polynomial numerators for the inclusive weak
prefix cutoffs and strict suffix cutoffs of the actual Thakur power sums. -/
namespace MZV.OrdinaryGauge
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical
open CarlitzCutoffInterpolation CarlitzPellarin ValueAlgebra Joint WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance : Std.Associative (fun a b : R=>a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : R=>a*b) := ⟨mul_comm⟩

private theorem four (a b c d : R) : (a*b)*(c*d)=(a*c)*(b*d) := by ac_rfl

def Represents {q : Nat} (hq : 1<q) (w : Nat) (S : Nat→Series K) (F : Poly R) :=
  Bounded F.val (q*w/(q-1)) ∧ rationalCoefficients one hd F.val ∧ ∀ n,
    (Polynomial.evaluate (iterate q θ n)).cast F=
      powK (ell (nodes one hd hq) n) w*(incl one hd).cast (S n)

def Numerator {q : Nat} (hq : 1<q) (w : Nat) (S : Nat→Series K) :=
  ∃ F : Poly R, Represents one hd hq w S F

private def binomial : Poly R := Polynomial.consts.cast θ-Polynomial.Z
private theorem bin_eval (y : R) : (Polynomial.evaluate y).cast (binomial one hd)=θ-y := by
  unfold binomial;rw [map_sub,Polynomial.eval_const,Polynomial.eval_Z]

private theorem bin_bound : Bounded (binomial one hd).val 1 := by
  intro i hi;change (if i=0 then θ else 0)-(if i=1 then (1:R) else 0)=0
  rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]

private theorem bin_rat : rationalCoefficients one hd (binomial one hd).val :=
  (coefficients_closed one hd).sub (lift_rational one hd (theta_rational one hd)) (variable_rational one hd 1)

private theorem spread_eval {q : Nat} (hq : 0<q) (y : R) (P : Poly R) {m : Nat} (bd : Bounded P.val m) :
    let S : Poly R := ⟨spread q P.val,q*m,spread_bound P.val bd⟩;
    (Polynomial.evaluate y).cast S=(Polynomial.evaluate (powK y q)).cast P := by
  let S : Poly R:=⟨spread q P.val,q*m,spread_bound P.val bd⟩
  change Polynomial.chosenValue y S=Polynomial.chosenValue (powK y q) P
  rw [Polynomial.value_eq y S (m:=q*m) (spread_bound P.val bd),Polynomial.value_eq _ P bd,value_spread,
    Nat.mul_div_cancel_left _ hq]
  apply same_sum;intro i _;rw [pow_iters]

private theorem spread_rat {q : Nat} {F : Series R} (rat : rationalCoefficients one hd F) :
    rationalCoefficients one hd (spread q F) := by
  intro i;change IsRational hd (if i%q=0 then F.coeff (i/q) else (0:R))
  split <;> first | exact rat _ | exact rational_zero one hd

private theorem minus_at (a b : R) : -(a-b)=b-a := by
  symm;apply neg_unique
  rw [sub_eq_add_neg,sub_eq_add_neg]
  calc
    _ = (b+ -b)+(a+ -a) := by
      letI : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
      letI : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩
      ac_rfl
    _ = 0 := by rw [add_neg,add_neg,add_zero]

/-- Both strict and inclusive finite sums of a lifted summand, before
and after the degree n term, expressed by the same gauge polynomial. -/
theorem finite_gauge_nodes {q w : Nat} (hq : 1<q) (pw : 0<w) (F : Poly R) (Xn : Nat→Series K)
    (G : Series R) (bd : Bounded G (w/(q-1))) (rG : rationalCoefficients one hd G)
    (eg : spread q G=powK (nodeFactor 1 θ) w*G+F.val)
    (node : ∀ n, (Polynomial.evaluate (iterate q θ n)).cast F=
      powK (ell (nodes one hd hq) n) w*(incl one hd).cast (Xn n)) :
    let P : Poly R := ⟨G,w/(q-1),bd⟩
    let H := powK (Polynomial.consts.cast θ-Polynomial.Z) w*P
    let S : Poly R := ⟨spread q G,q*(w/(q-1)),spread_bound G bd⟩
    Represents one hd hq w (degreeSum Xn) H ∧ Represents one hd hq w (fun n=>degreeSum Xn (n+1)) S := by
  let v:=w/(q-1)
  let P : Poly R:=⟨G,v,bd⟩
  let S : Poly R:=⟨spread q G,q*v,spread_bound G bd⟩
  let H := powK (binomial one hd) w*P
  have proj (m : Nat) : (powK (binomial one hd) m).val=powK (nodeFactor 1 θ) m :=
    (@Polynomial.incl R _).pow (binomial one hd) m
  have eq : S=H+F := by apply Subtype.ext;change spread q G=(powK (binomial one hd) w).val*G+F.val;rw [proj];exact eg
  have succ (y : R) : (Polynomial.evaluate (powK y q)).cast P=
      powK (θ-y) w*(Polynomial.evaluate y).cast P+(Polynomial.evaluate y).cast F := by
    let E:=Polynomial.evaluate y
    have e := congrArg E.cast eq
    change E.cast S=E.cast (powK (binomial one hd) w*P+F) at e
    rw [E.add,E.mul,E.pow,bin_eval] at e
    exact (spread_eval one hd (by omega : 0<q) y P bd).symm.trans e
  let N:=nodes one hd hq
  let I:=incl one hd
  let y:=iterate q θ
  have val (n : Nat) : powK (θ-y n) w*(Polynomial.evaluate (y n)).cast P=
      powK (ell N n) w*I.cast (degreeSum Xn n) := by
    induction n with
    | zero =>
      change powK (θ-θ) w*_ = _*I.cast 0
      rw [sub_eq_add_neg,add_neg,pow_zero_base pw,zero_mul,I.zero,mul_zero]
    | succ n ih =>
      have step:=succ (y n)
      change (Polynomial.evaluate (y (n+1))).cast P=_ at step
      rw [ih,node n,←mul_add,←I.add] at step
      have hL : ell N (n+1)=(θ-y (n+1))*ell N n := by
        change -(y (n+1)-θ)*ell N n=_;rw [minus_at]
      rw [hL,pow_mul,step,mul_assoc];rfl
  have qpow : ∀ m, (powK (binomial one hd) m).val=seriesPow (binomial one hd).val m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => change (binomial one hd).val*(powK (binomial one hd) m).val=_;rw [ih];rfl
  have vq : q*v≤q*w/(q-1) := (Nat.le_div_iff_mul_le (by omega : 0<q-1)).mpr (by
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  have vp : w+v=q*w/(q-1) := by
    have e : q*w=w+w*(q-1) := by rw [Nat.mul_comm w, Nat.add_comm,←Nat.succ_mul,show (q-1).succ=q by omega]
    rw [e,Nat.add_mul_div_right _ _ (by omega : 0<q-1),Nat.add_comm]
  constructor
  · refine ⟨?_,?_,?_⟩
    · have hp : Bounded (powK (binomial one hd) w).val w := by
        rw [qpow];simpa using bounded_pow (bin_bound one hd) w
      rw [←vp];exact bounded_mul hp bd
    · apply (coefficients_closed one hd).mul _ rG
      change rationalCoefficients one hd (powK (binomial one hd) w).val
      rw [qpow,series_pow];exact (coefficients_closed one hd).pow (bin_rat one hd) w
    · intro n;change (Polynomial.evaluate (y n)).cast (powK (binomial one hd) w*P)=_
      rw [(Polynomial.evaluate _).mul,(Polynomial.evaluate _).pow,bin_eval];exact val n
  · refine ⟨fun i hi=>spread_bound G bd i (by change q*v<i;omega),spread_rat one hd rG,?_⟩
    intro n
    have step:=succ (y n)
    rw [val n,node n,←mul_add,←I.add] at step
    exact (spread_eval one hd (by omega : 0<q) (y n) P bd).trans step


theorem finite_numerators {q w : Nat} (hq : 1<q) (pw : 0<w) (F : Poly R) (Xn : Nat→Series K)
    (gauge : Solves one hd q w F.val)
    (node : ∀ n, (Polynomial.evaluate (iterate q θ n)).cast F=
      powK (ell (nodes one hd hq) n) w*(incl one hd).cast (Xn n)) :
    Numerator one hd hq w (degreeSum Xn) ∧ Numerator one hd hq w (fun n=>degreeSum Xn (n+1)) := by
  obtain ⟨G,bd,rG,eg⟩:=gauge
  have h:=finite_gauge_nodes one hd hq pw F Xn G bd rG eg node
  exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩

noncomputable def headPoly {q : Nat} (hq : 1<q) (k : Nat) : Poly R :=
  interpolator (mapNodes Polynomial.consts (nodes one hd hq)) Polynomial.Z k

theorem head_val {q : Nat} (hq : 1<q) (k : Nat) :
    (headPoly one hd hq k).val=interpolator (mapNodes constants (nodes one hd hq)) (CarlitzSubspace.X 1) k := by
  change (@Polynomial.incl R _).cast _=_
  rw [headPoly,map_interpolator];rfl

theorem head_at {q : Nat} (hq : 1<q) (k : Nat) (y : R) :
    (Polynomial.evaluate y).cast (headPoly one hd hq k)=interpolator (nodes one hd hq) y k := by
  rw [headPoly,map_interpolator,Polynomial.eval_Z]
  have eq (N : Nodes R q) : mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N := by
    cases N with
    | mk t iv u => simp only [mapNodes,Polynomial.eval_const]
  rw [eq]

theorem empty_numerator {q : Nat} (hq : 1<q) : Numerator one hd hq 0 (fun _=>1) :=
  ⟨1,by simp only [Nat.mul_zero,Nat.zero_div];exact bounded_X 0,(coefficients_closed one hd).one,
    fun n=>by rw [(Polynomial.evaluate _).one,powK,(incl one hd).one,mul_one]⟩

variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq

/-- The actual single-step forcing and its lifted polynomial equation. -/
theorem head_gauge (k t : Nat) (S : Nat→Series K) (P : Poly R)
    (bd : Bounded P.val (q₀*t/(q₀-1))) (rat : rationalCoefficients one hd P.val)
    (ev : ∀ n,(Polynomial.evaluate (iterate q₀ θ n)).cast P=
      powK (ell (nodes one hd hq) n) t*(incl one hd).cast (S n))
    (v : Series K) (lim : Weak.Limit (degreeSum (fun n=>powerSum A n (k+1)*S n)) v)
    (per : Jets.PeriodLine q₀ (k+1+t) v) :
    let F:=headPoly one hd hq k*P
    Solves one hd q₀ (k+1+t) F.val ∧ ∀ n,
      (Polynomial.evaluate (iterate q₀ θ n)).cast F=
      powK (ell (nodes one hd hq) n) (k+1+t)*(incl one hd).cast (powerSum A n (k+1)*S n) := by
  let F:=headPoly one hd hq k*P
  let b:=q₀*k/(q₀-1)+q₀*t/(q₀-1)
  let w:=k+1+t
  let N:=nodes one hd hq
  let I:=incl one hd
  let y:=iterate q₀ θ
  let Xn:=fun n=>powerSum A n (k+1)*S n
  have conv : (q₀-1)*b<q₀*w := by
    have le (m : Nat) : (q₀-1)*(q₀*m/(q₀-1))≤q₀*m := by
      rw [Nat.mul_comm];exact Nat.div_mul_le_self .. 
    dsimp [b,w];rw [Nat.mul_add,Nat.mul_add,Nat.mul_succ];have := le k;have := le t;omega
  have bF : Bounded F.val b := by
    apply bounded_mul _ bd;rw [head_val];exact interpolator_bounded hq _ k
  have rF : rationalCoefficients one hd F.val := by
    apply (coefficients_closed one hd).mul _ rat;rw [head_val];exact interp_rational one hd hq k
  have node (n : Nat) : (Polynomial.evaluate (y n)).cast F=powK (ell N n) w*I.cast (Xn n) := by
    change (Polynomial.evaluate (y n)).cast (headPoly one hd hq k*P)=_
    rw [(Polynomial.evaluate _).mul,head_at,actual_interpolation one hd A hp size hq,ev n]
    change (_*_)*(_*_)=powK (ell N n) ((k+1)+t)*I.cast (powerSum A n (k+1)*S n)
    rw [FieldMoments.pow_add (ell N n) (k+1) t,I.mul];exact four one hd _ _ _ _
  have values (n : Nat) : I.cast (Xn n)=I.cast (degreeFactor q₀ n w)*valueAt (y n) F.val b := by
    rw [←Polynomial.value_eq _ F bF]
    change _=I.cast _*(Polynomial.evaluate (y n)).cast F
    rw [node];change _=I.cast (seriesPow _ w)*(_*_)
    have uu : I.cast (invEll q₀ n)*ell N n=1 := (mul_comm ..).trans (ell_inverse one hd A hp size hq n)
    rw [series_pow,I.pow,←mul_assoc,←pow_mul,uu,pow_one_base,one_mul]
  have fr:=Geometric.frobenius_of_characteristic hp.1 (characteristic_of_prime_power A one hd hp size) hd
  exact ⟨lifting one hd hq size fr (by omega : 0<k+1+t) F.val bF rF conv Xn v values lim per,node⟩

/-- Adjoining one positive letter to an actual finite cutoff numerator.
Taking either of the two finite sums corresponds to strict or weak extension. -/
theorem extend {a t : Nat} (ha : 0<a) {S : Nat→Series K} (hs : Numerator one hd hq t S)
    {v : Series K} (lim : Weak.Limit (degreeSum (fun n=>powerSum A n a*S n)) v)
    (per : Jets.PeriodLine q₀ (a+t) v) :
    Numerator one hd hq (a+t) (degreeSum (fun n=>powerSum A n a*S n)) ∧
    Numerator one hd hq (a+t) (fun n=>degreeSum (fun i=>powerSum A i a*S i) (n+1)) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨P,bd,rat,ev⟩:=hs
  obtain ⟨g,node⟩:=head_gauge one hd A hp size hq k t S P bd rat ev v lim per
  exact finite_numerators one hd hq (by omega) _ _ g node

omit hp size in
theorem product_numerator {s t : Nat} {S T : Nat→Series K}
    (sn : Numerator one hd hq s S) (tn : Numerator one hd hq t T) :
    Numerator one hd hq (s+t) (fun n=>S n*T n) := by
  obtain ⟨P,bP,rP,vP⟩:=sn;obtain ⟨Q,bQ,rQ,vQ⟩:=tn
  let e:=q₀-1
  have pe : 0<e:=by dsimp[e];omega
  have le : q₀*s/e+q₀*t/e≤q₀*(s+t)/e := (Nat.le_div_iff_mul_le pe).mpr (by
    rw [Nat.add_mul,Nat.mul_add];exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..))
  refine ⟨P*Q,fun n hn=>bounded_mul bP bQ n (Nat.lt_of_le_of_lt le hn),(coefficients_closed one hd).mul rP rQ,?_⟩
  intro n;rw [(Polynomial.evaluate _).mul,vP n,vQ n,(incl one hd).mul,FieldMoments.pow_add _ s t]
  exact four one hd _ _ _ _

omit hp size hq in
theorem strict_step (a : Nat) (t : Word) (n : Nat) :
    degreeSum (fun d=>powerSum A d a*cutoff (powerSum A) d t) n=cutoff (powerSum A) n (a::t) := by
  induction n with
  | zero => rfl
  | succ n ih=>rw [degreeSum,ih,cutoff_succ_cons]

omit hp size hq in
theorem weak_step (a : Nat) (P : Word) (n : Nat) :
    degreeSum (fun d=>powerSum A d a*Thakur.Weak.inclusive A d P) (n+1)=Thakur.Weak.inclusive A n (P++[a]) := by
  simp only [Thakur.Weak.inclusive,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,Thakur.Weak.descending]

theorem strict_cutoffs (I : Word) (pos : Positive I)
    (all : ∀ u T, I=u++T → T≠[] → Thakur.Weak.Eulerian A T) :
    Numerator one hd hq I.sum (fun n=>cutoff (powerSum A) n I) := by
  induction I with
  | nil => exact empty_numerator one hd hq
  | cons a t ih =>
    have pa:=pos a (List.mem_cons_self ..)
    have prev:=ih (fun i hi=>pos i (List.mem_cons_of_mem _ hi))
      (fun u T eq ne=>all (a::u) T (by rw [eq];rfl) ne)
    let v:=zeta A (a::t)
    have lin : Weak.Limit (degreeSum (fun n=>powerSum A n a*cutoff (powerSum A) n t)) v := by
      intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
      rw [strict_step];exact zeta_coefficient_stable A (n:=i) (D:=n) t pa (by omega)
    have h:= (extend one hd A hp size hq pa prev lin (Or.inr (all [] _ rfl (by simp)))).1
    simpa only [strict_step] using h

theorem weak_cutoffs (P : Word) (pos : Positive P) (per : Thakur.Weak.PrefixPeriods A P) :
    Numerator one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) := by
  have rec (L : Word) : ∀ (P : Word), P=L.reverse → Positive P → Thakur.Weak.PrefixPeriods A P →
      Numerator one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) := by
    induction L with
    | nil => rintro _ rfl _ _;exact empty_numerator one hd hq
    | cons a L ih =>
      rintro _ rfl pos per;rw [List.reverse_cons] at pos per ⊢
      let P:=L.reverse
      change Thakur.Weak.PrefixPeriods A (P++[a]) at per
      change Numerator one hd hq (P++[a]).sum (fun n=>Thakur.Weak.inclusive A n (P++[a]))
      have pp : Positive P:=fun i hi=>pos i (List.mem_append_left _ hi)
      have pa : 0<a:=pos a (List.mem_append_right _ (List.mem_singleton_self _))
      have prev:=ih P rfl pp (fun u v eq ne=>per u (v++[a]) (by rw [eq,List.append_assoc]) ne)
      obtain ⟨x,lim,line⟩:=per (P++[a]) [] (List.append_nil _).symm (by simp)
      have l : Weak.Limit (degreeSum (fun n=>powerSum A n a*Thakur.Weak.inclusive A n P)) x := by
        intro j;obtain ⟨L,hh⟩:=lim j
        refine ⟨L+1,fun n hn i hi=>?_⟩
        cases n with
        | zero => omega
        | succ n=>rw [weak_step];exact hh n (by omega) i hi
      have wt : ∀ U : Word,(U++[a]).sum=a+U.sum := by
        intro U;induction U with
        | nil=>simp
        | cons b U ih=>simp only [List.cons_append,List.sum_cons,ih];omega
      rw [wt P] at line ⊢
      have h:=(extend one hd A hp size hq pa prev l line).2
      simpa only [weak_step] using h
  exact rec P.reverse P (List.reverse_reverse _).symm pos per

end MZV.OrdinaryGauge
